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
def q11EdgeS002G037082P02U : Rat := ((9505452199907450341949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082P02LogArgument : Rat := ((91424209947251838096650814114805357029118601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082P02AtanArgument : Rat := ((9505452199907450341949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082P02U_exact : q11EdgeS002G037082X - pinnedEdge 2 = q11EdgeS002G037082P02U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (16 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (9505452199907450341949 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 2) = N3.frac (9505452199907450341949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P02U = N3.frac (9505452199907450341949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9505452199907450341949 : Int) * 5040830206232774005000 = (9505452199907450341949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 2) = q11EdgeS002G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P02LogArgument_exact : q11EdgeS002G037082P02U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P02LogArgument := by
  have hBridge1 : q11EdgeS002G037082P02U = N3.frac (9505452199907450341949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9505452199907450341949 : Int) * (9505452199907450341949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (90353621524725387298548314114805357029118601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082P02U * q11EdgeS002G037082P02U) = N3.frac (90353621524725387298548314114805357029118601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02U ^ 2) = (q11EdgeS002G037082P02U * q11EdgeS002G037082P02U) := pow_two q11EdgeS002G037082P02U
  have hBridge8 : (q11EdgeS002G037082P02U ^ 2) = N3.frac (90353621524725387298548314114805357029118601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90353621524725387298548314114805357029118601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P02U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P02LogArgument = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 = (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P02U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P02AtanArgument_exact : q11EdgeS002G037082P02U / q11EdgeS002G037082Y = q11EdgeS002G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P02U = N3.frac (9505452199907450341949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9505452199907450341949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (9505452199907450341949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P02U / q11EdgeS002G037082Y) = N3.frac (9505452199907450341949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P02AtanArgument = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9505452199907450341949 : Int) * 1034692428950000000000 = (9505452199907450341949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P02U / q11EdgeS002G037082Y) = q11EdgeS002G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P02LogK : Int := 2
def q11EdgeS002G037082P02LogDown : Rat := ((989001415471 : Rat) / 1099511627776)
def q11EdgeS002G037082P02LogUp : Rat := ((61812588467 : Rat) / 68719476736)
def q11EdgeS002G037082P02LogY : Rat := ((-110510212305 : Rat) / 2088513043247)
theorem q11EdgeS002G037082P02LogK_exact : logRed q11EdgeS002G037082P02LogArgument = q11EdgeS002G037082P02LogK := by
  have hBridge1 : q11EdgeS002G037082P02LogArgument = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8983868750832053945883482963888909244158599 : Int) * 91424209947251838096650814114805357029118601 + (32323656017920695598107508349160264035699553 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P02LogArgument.num = (91424209947251838096650814114805357029118601 : Int) ∧ q11EdgeS002G037082P02LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-8983868750832053945883482963888909244158599) (32323656017920695598107508349160264035699553) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91424209947251838096650814114805357029118601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91424209947251838096650814114805357029118601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91424209947251838096650814114805357029118601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91424209947251838096650814114805357029118601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P02LogArgument / pow2z (2 : Int)) = N3.frac (91424209947251838096650814114805357029118601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101639876672275003628821495189614960100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101639876672275003628821495189614960099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91424209947251838096650814114805357029118601 : Int) * 3 ≤ (4 : Int) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132286876847344500225333538414043769312644197 rfl
  have hBridge42 : (q11EdgeS002G037082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101639876672275003628821495189614960100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101639876672275003628821495189614960099999999 rfl
  have hInt45 : (2 : Int) * 101639876672275003628821495189614960100000000 ≤ (91424209947251838096650814114805357029118601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70992876497205507032309451965186150887355803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91424209947251838096650814114805357029118601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G037082P02LogDown_exact : rdn (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK) = q11EdgeS002G037082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogArgument = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91424209947251838096650814114805357029118601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK) = N3.frac (91424209947251838096650814114805357029118601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989001415471 : Int) * 101639876672275003628821495189614960100000000 ≤ (91424209947251838096650814114805357029118601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59787832780426007125421570113848708969861376 rfl
  have hInt18 : (91424209947251838096650814114805357029118601 : Int) * 1099511627776 < ((989001415471 : Int)+1) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41852043891848996503399925075766251130138623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK)) = N3.frac (989001415471) 1099511627776 := root129_rdn_cert (989001415471 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P02LogDown = N3.frac (989001415471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989001415471 : Int) * 1099511627776 = (989001415471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK)) = q11EdgeS002G037082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P02LogUp_exact : rup (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK) = q11EdgeS002G037082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogArgument = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91424209947251838096650814114805357029118601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (91424209947251838096650814114805357029118601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK) = N3.frac (91424209947251838096650814114805357029118601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989001415472 : Int)-1) * 101639876672275003628821495189614960100000000 < (91424209947251838096650814114805357029118601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59787832780426007125421570113848708969861375 rfl
  have hInt18 : (91424209947251838096650814114805357029118601 : Int) * 1099511627776 ≤ (989001415472 : Int) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41852043891848996503399925075766251130138624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK)) = N3.frac (989001415472) 1099511627776 := root129_rup_cert (989001415472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P02LogUp = N3.frac (61812588467) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989001415472 : Int) * 68719476736 = (61812588467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P02LogArgument / pow2z q11EdgeS002G037082P02LogK)) = q11EdgeS002G037082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P02LogY_exact : logCoordinate q11EdgeS002G037082P02LogDown = q11EdgeS002G037082P02LogY := by
  have hBridge1 : q11EdgeS002G037082P02LogDown = N3.frac (989001415471) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((989001415471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-110510212305 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P02LogDown - (1 : Rat)) = N3.frac (-110510212305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((989001415471 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2088513043247 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P02LogDown + (1 : Rat)) = N3.frac (2088513043247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-110510212305 : Int) * 1099511627776 * (2088513043247 : Int) = (-110510212305 : Int) * 1099511627776 * (2088513043247 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P02LogDown - (1 : Rat)) / (q11EdgeS002G037082P02LogDown + (1 : Rat))) = N3.frac (-110510212305) (2088513043247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P02LogDown = ((q11EdgeS002G037082P02LogDown - (1 : Rat)) / (q11EdgeS002G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P02LogDown = N3.frac (-110510212305) (2088513043247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt23 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-110510212305 : Int) * 2088513043247 = (-110510212305 : Int) * 2088513043247 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P02LogDown = q11EdgeS002G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P02LogH0 : Rat := ((121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748 : Rat) / 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773)
def q11EdgeS002G037082P02LogH1 : Rat := ((27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717 : Rat) / 83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591)
def q11EdgeS002G037082P02LogH2 : Rat := ((6402999011999766021608903175179406879700850132261799078224079500401035303008 : Rat) / 31950957738524975064835390673090291960721707912751654145222666360610962445665)
def q11EdgeS002G037082P02LogH3 : Rat := ((209743409275760130981093376316445185127593403827191 : Rat) / 1465006301309700730455131198954806804953948424964237)
def q11EdgeS002G037082P02LogH4 : Rat := ((48090666613154563776050324 : Rat) / 431826786449471683937997891)
def q11EdgeS002G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P02LogP1 : Rat := ((12212507023696173413025 : Rat) / 4361886731812845292303009)
def q11EdgeS002G037082P02LogP2 : Rat := ((149145327803828367921072041770152877239650625 : Rat) / 19026055861164944551365340246166322142259070454081)
def q11EdgeS002G037082P02LogP3 : Rat := ((1821438363355722121416643842363869512208922803002790791464824390625 : Rat) / 82989500619545389778793222527507251846030410162991309468110821715872629729)
def q11EdgeS002G037082P02LogP4 : Rat := ((22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625 : Rat) / 361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561)
def q11EdgeS002G037082P02LogP5 : Rat := ((271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625 : Rat) / 1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049)
def q11EdgeS002G037082P02LogP6 : Rat := ((3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625 : Rat) / 6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441)
theorem q11EdgeS002G037082P02LogH6_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 6 0 = q11EdgeS002G037082P02LogH6 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P02LogH5_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 5 1 = q11EdgeS002G037082P02LogH5 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4361886731812845292303009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH6)) = q11EdgeS002G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 5 0 q11EdgeS002G037082P02LogH6 q11EdgeS002G037082P02LogH5 q11EdgeS002G037082P02LogH6_exact hBridge32
theorem q11EdgeS002G037082P02LogH4_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 4 2 = q11EdgeS002G037082P02LogH4 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH4 = N3.frac (48090666613154563776050324) (431826786449471683937997891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47980754049941298215333099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (1 : Int) * (47980754049941298215333099 : Int) = (12212507023696173413025 : Int) * 4361886731812845292303009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH5) = N3.frac (12212507023696173413025) (47980754049941298215333099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47980754049941298215333099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431826786449471683937997891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47980754049941298215333099 + (12212507023696173413025 : Int) * 9) * (431826786449471683937997891 : Int) = (48090666613154563776050324 : Int) * 9 * 47980754049941298215333099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH5)) = N3.frac (48090666613154563776050324) (431826786449471683937997891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431826786449471683937997891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431826786449471683937997891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48090666613154563776050324 : Int) * 431826786449471683937997891 = (48090666613154563776050324 : Int) * 431826786449471683937997891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH5)) = q11EdgeS002G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 4 1 q11EdgeS002G037082P02LogH5 q11EdgeS002G037082P02LogH4 q11EdgeS002G037082P02LogH5_exact hBridge32
theorem q11EdgeS002G037082P02LogH3_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 3 3 = q11EdgeS002G037082P02LogH3 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH3 = N3.frac (209743409275760130981093376316445185127593403827191) (1465006301309700730455131198954806804953948424964237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH4 = N3.frac (48090666613154563776050324) (431826786449471683937997891) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431826786449471683937997891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209286614472814390065018742707829543564849774994891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (48090666613154563776050324 : Int) * (209286614472814390065018742707829543564849774994891 : Int) = (65256400420820130867804801230805937534804118900 : Int) * 4361886731812845292303009 * 431826786449471683937997891 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH4) = N3.frac (65256400420820130867804801230805937534804118900) (209286614472814390065018742707829543564849774994891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209286614472814390065018742707829543564849774994891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1465006301309700730455131198954806804953948424964237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209286614472814390065018742707829543564849774994891 + (65256400420820130867804801230805937534804118900 : Int) * 7) * (1465006301309700730455131198954806804953948424964237 : Int) = (209743409275760130981093376316445185127593403827191 : Int) * 7 * 209286614472814390065018742707829543564849774994891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH4)) = N3.frac (209743409275760130981093376316445185127593403827191) (1465006301309700730455131198954806804953948424964237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1465006301309700730455131198954806804953948424964237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1465006301309700730455131198954806804953948424964237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209743409275760130981093376316445185127593403827191 : Int) * 1465006301309700730455131198954806804953948424964237 = (209743409275760130981093376316445185127593403827191 : Int) * 1465006301309700730455131198954806804953948424964237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH4)) = q11EdgeS002G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 3 2 q11EdgeS002G037082P02LogH4 q11EdgeS002G037082P02LogH3 q11EdgeS002G037082P02LogH4_exact hBridge32
theorem q11EdgeS002G037082P02LogH2_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 2 4 = q11EdgeS002G037082P02LogH2 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH2 = N3.frac (6402999011999766021608903175179406879700850132261799078224079500401035303008) (31950957738524975064835390673090291960721707912751654145222666360610962445665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH3 = N3.frac (209743409275760130981093376316445185127593403827191) (1465006301309700730455131198954806804953948424964237) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1465006301309700730455131198954806804953948424964237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6390191547704995012967078134618058392144341582550330829044533272122192489133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (209743409275760130981093376316445185127593403827191 : Int) * (6390191547704995012967078134618058392144341582550330829044533272122192489133 : Int) = (2561492858954201728365008112269697511301709942293649835909245655768562775 : Int) * 4361886731812845292303009 * 1465006301309700730455131198954806804953948424964237 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH3) = N3.frac (2561492858954201728365008112269697511301709942293649835909245655768562775) (6390191547704995012967078134618058392144341582550330829044533272122192489133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6390191547704995012967078134618058392144341582550330829044533272122192489133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31950957738524975064835390673090291960721707912751654145222666360610962445665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6390191547704995012967078134618058392144341582550330829044533272122192489133 + (2561492858954201728365008112269697511301709942293649835909245655768562775 : Int) * 5) * (31950957738524975064835390673090291960721707912751654145222666360610962445665 : Int) = (6402999011999766021608903175179406879700850132261799078224079500401035303008 : Int) * 5 * 6390191547704995012967078134618058392144341582550330829044533272122192489133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH3)) = N3.frac (6402999011999766021608903175179406879700850132261799078224079500401035303008) (31950957738524975064835390673090291960721707912751654145222666360610962445665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31950957738524975064835390673090291960721707912751654145222666360610962445665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31950957738524975064835390673090291960721707912751654145222666360610962445665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6402999011999766021608903175179406879700850132261799078224079500401035303008 : Int) * 31950957738524975064835390673090291960721707912751654145222666360610962445665 = (6402999011999766021608903175179406879700850132261799078224079500401035303008 : Int) * 31950957738524975064835390673090291960721707912751654145222666360610962445665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH3)) = q11EdgeS002G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 2 3 q11EdgeS002G037082P02LogH3 q11EdgeS002G037082P02LogH2 q11EdgeS002G037082P02LogH3_exact hBridge32
theorem q11EdgeS002G037082P02LogH1_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 1 5 = q11EdgeS002G037082P02LogH1 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH1 = N3.frac (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717) (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH2 = N3.frac (6402999011999766021608903175179406879700850132261799078224079500401035303008) (31950957738524975064835390673090291960721707912751654145222666360610962445665) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31950957738524975064835390673090291960721707912751654145222666360610962445665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (6402999011999766021608903175179406879700850132261799078224079500401035303008 : Int) * (27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197 : Int) = (15639334081353360297807015965594080365702511106690841308999443318694406267197851725664518881775840 : Int) * 4361886731812845292303009 * 31950957738524975064835390673090291960721707912751654145222666360610962445665 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH2) = N3.frac (15639334081353360297807015965594080365702511106690841308999443318694406267197851725664518881775840) (27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197 + (15639334081353360297807015965594080365702511106690841308999443318694406267197851725664518881775840 : Int) * 3) * (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 : Int) = (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717 : Int) * 3 * 27873291725677008365948755207083051900282170546385930278030709653776102551736928389984993635775701197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH2)) = N3.frac (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717) (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717 : Int) * 83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 = (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717 : Int) * 83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH2)) = q11EdgeS002G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 1 4 q11EdgeS002G037082P02LogH2 q11EdgeS002G037082P02LogH1 q11EdgeS002G037082P02LogH2_exact hBridge32
theorem q11EdgeS002G037082P02LogH0_exact : hsum (q11EdgeS002G037082P02LogY ^ 2) 0 6 = q11EdgeS002G037082P02LogH0 := by
  have hBridge1 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt2 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge6 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge8 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P02LogH0 = N3.frac (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748) (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P02LogH1 = N3.frac (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717) (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591) := rfl
  have hInt19 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12212507023696173413025 : Int) * (27920209727921068446842176254979834141379278079706002801957707983732185770538521945161987192421028717 : Int) * (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) = (113658585801768758431794798848329272267305844080610648465308560953177199730861164230916510591626716029828754821898475612975 : Int) * 4361886731812845292303009 * 83619875177031025097846265621249155700846511639157790834092128961328307655210785169954980907327103591 := rfl
  have hBridge23 : ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH1) = N3.frac (113658585801768758431794798848329272267305844080610648465308560953177199730861164230916510591626716029828754821898475612975) (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 + (113658585801768758431794798848329272267305844080610648465308560953177199730861164230916510591626716029828754821898475612975 : Int) * 1) * (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) = (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748 : Int) * 1 * 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH1)) = N3.frac (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748) (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748 : Int) * 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 = (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748 : Int) * 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P02LogY ^ 2) * q11EdgeS002G037082P02LogH1)) = q11EdgeS002G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 0 5 q11EdgeS002G037082P02LogH1 q11EdgeS002G037082P02LogH0 q11EdgeS002G037082P02LogH1_exact hBridge32
theorem q11EdgeS002G037082P02LogP0_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P02LogP0 := by
  have hBridge1 : q11EdgeS002G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P02LogP1_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P02LogP1 := by
  have hBridge1 : q11EdgeS002G037082P02LogP1 = N3.frac (12212507023696173413025) (4361886731812845292303009) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12212507023696173413025 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 1 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP0 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12212507023696173413025 : Int) * 4361886731812845292303009 = (12212507023696173413025 : Int) * 4361886731812845292303009 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP0 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 0 q11EdgeS002G037082P02LogP0 q11EdgeS002G037082P02LogP1 q11EdgeS002G037082P02LogP0_exact hBridge19
theorem q11EdgeS002G037082P02LogP2_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P02LogP2 := by
  have hBridge1 : q11EdgeS002G037082P02LogP2 = N3.frac (149145327803828367921072041770152877239650625) (19026055861164944551365340246166322142259070454081) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP1 = N3.frac (12212507023696173413025) (4361886731812845292303009) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19026055861164944551365340246166322142259070454081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12212507023696173413025 : Int) * (12212507023696173413025 : Int) * (19026055861164944551365340246166322142259070454081 : Int) = (149145327803828367921072041770152877239650625 : Int) * 4361886731812845292303009 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP1 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (149145327803828367921072041770152877239650625) (19026055861164944551365340246166322142259070454081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19026055861164944551365340246166322142259070454081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19026055861164944551365340246166322142259070454081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149145327803828367921072041770152877239650625 : Int) * 19026055861164944551365340246166322142259070454081 = (149145327803828367921072041770152877239650625 : Int) * 19026055861164944551365340246166322142259070454081 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP1 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 1 q11EdgeS002G037082P02LogP1 q11EdgeS002G037082P02LogP2 q11EdgeS002G037082P02LogP1_exact hBridge19
theorem q11EdgeS002G037082P02LogP3_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P02LogP3 := by
  have hBridge1 : q11EdgeS002G037082P02LogP3 = N3.frac (1821438363355722121416643842363869512208922803002790791464824390625) (82989500619545389778793222527507251846030410162991309468110821715872629729) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP2 = N3.frac (149145327803828367921072041770152877239650625) (19026055861164944551365340246166322142259070454081) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (19026055861164944551365340246166322142259070454081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82989500619545389778793222527507251846030410162991309468110821715872629729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149145327803828367921072041770152877239650625 : Int) * (12212507023696173413025 : Int) * (82989500619545389778793222527507251846030410162991309468110821715872629729 : Int) = (1821438363355722121416643842363869512208922803002790791464824390625 : Int) * 19026055861164944551365340246166322142259070454081 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP2 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (1821438363355722121416643842363869512208922803002790791464824390625) (82989500619545389778793222527507251846030410162991309468110821715872629729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82989500619545389778793222527507251846030410162991309468110821715872629729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82989500619545389778793222527507251846030410162991309468110821715872629729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1821438363355722121416643842363869512208922803002790791464824390625 : Int) * 82989500619545389778793222527507251846030410162991309468110821715872629729 = (1821438363355722121416643842363869512208922803002790791464824390625 : Int) * 82989500619545389778793222527507251846030410162991309468110821715872629729 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP2 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 2 q11EdgeS002G037082P02LogP2 q11EdgeS002G037082P02LogP3 q11EdgeS002G037082P02LogP2_exact hBridge19
theorem q11EdgeS002G037082P02LogP4_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P02LogP4 := by
  have hBridge1 : q11EdgeS002G037082P02LogP4 = N3.frac (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625) (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP3 = N3.frac (1821438363355722121416643842363869512208922803002790791464824390625) (82989500619545389778793222527507251846030410162991309468110821715872629729) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (82989500619545389778793222527507251846030410162991309468110821715872629729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1821438363355722121416643842363869512208922803002790791464824390625 : Int) * (12212507023696173413025 : Int) * (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 : Int) = (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625 : Int) * 82989500619545389778793222527507251846030410162991309468110821715872629729 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP3 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625) (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625 : Int) * 361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 = (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625 : Int) * 361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP3 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 3 q11EdgeS002G037082P02LogP3 q11EdgeS002G037082P02LogP4 q11EdgeS002G037082P02LogP3_exact hBridge19
theorem q11EdgeS002G037082P02LogP5_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P02LogP5 := by
  have hBridge1 : q11EdgeS002G037082P02LogP5 = N3.frac (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625) (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP4 = N3.frac (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625) (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22244328805711419217069244795388579731086359097196655723989098911863615694628672062890625 : Int) * (12212507023696173413025 : Int) * (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 : Int) = (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625 : Int) * 361990801632168939817516301390688985717950266836180912701697527971118214957622446623181735529554561 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP4 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625) (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625 : Int) * 1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 = (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625 : Int) * 1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP4 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 4 q11EdgeS002G037082P02LogP4 q11EdgeS002G037082P02LogP5 q11EdgeS002G037082P02LogP4_exact hBridge19
theorem q11EdgeS002G037082P02LogP6_exact : (q11EdgeS002G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P02LogP6 := by
  have hBridge1 : q11EdgeS002G037082P02LogP6 = N3.frac (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625) (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441) := rfl
  have hBridge2 : q11EdgeS002G037082P02LogP5 = N3.frac (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625) (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049) := rfl
  have hBridge3 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hInt4 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge8 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge10 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge9.trans hBridge8
  have hInt11 : (1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271659021777157820004877754370552897466852497226511824945046173561561458046192087946662254283405408853525390625 : Int) * (12212507023696173413025 : Int) * (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 : Int) = (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625 : Int) * 1578962874677653360304062825703304476754816169075829266990347590986324071252249496490160113655184089680861317267051609974049 * 4361886731812845292303009 := rfl
  have hBridge15 : (q11EdgeS002G037082P02LogP5 * (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625) (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625 : Int) * 6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 = (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625 : Int) * 6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 := rfl
  have hBridge19 : (q11EdgeS002G037082P02LogP5 * (q11EdgeS002G037082P02LogY ^ 2)) = q11EdgeS002G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02LogY ^ 2) 5 q11EdgeS002G037082P02LogP5 q11EdgeS002G037082P02LogP6 q11EdgeS002G037082P02LogP5_exact hBridge19
def q11EdgeS002G037082P02LogPositive : QI := ⟨((703890157913 : Rat) / 549755813888), ((351945078957 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082P02LogPositive_exact : logPos q11EdgeS002G037082P02LogArgument q11EdgeS002G037082P02LogK = q11EdgeS002G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P02LogArgument q11EdgeS002G037082P02LogK q11EdgeS002G037082P02LogDown q11EdgeS002G037082P02LogUp q11EdgeS002G037082P02LogY q11EdgeS002G037082P02LogH0 q11EdgeS002G037082P02LogP6 q11EdgeS002G037082P02LogPositive
    q11EdgeS002G037082P02LogDown_exact q11EdgeS002G037082P02LogUp_exact q11EdgeS002G037082P02LogY_exact q11EdgeS002G037082P02LogH0_exact q11EdgeS002G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02LogDown = N3.frac (989001415471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P02LogUp = N3.frac (61812588467) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G037082P02LogY = N3.frac (-110510212305) (2088513043247) := rfl
  have hBridge7 : q11EdgeS002G037082P02LogH0 = N3.frac (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748) (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773) := rfl
  have hBridge8 : q11EdgeS002G037082P02LogP6 = N3.frac (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625) (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (989001415471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989001415470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2088513043247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088513043246 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-110510212305 : Int) * 1 < (0 : Int) * 2088513043247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110510212304 rfl
  have hBridge16 : q11EdgeS002G037082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082P02LogY) = N3.frac (110510212305) (2088513043247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-110510212305) (2088513043247))
  have hInt18 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-110510212305 : Int) * (121693799935981077501844632378002773982388150862919464206722073066900130686154072393973245262040801621456150184384872443614748 : Int) * (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) = (-13448407667127464283191509353217763564672644882777598941601704702752855910359131864198322936397964344759507400124337149574209943109074140 : Int) * 2088513043247 * 121580141350179308743412837579154444710120845018838853558256764505946953486423211229742328751449174905426321429562973968001773 := rfl
  have hBridge22 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0) = N3.frac (-13448407667127464283191509353217763564672644882777598941601704702752855910359131864198322936397964344759507400124337149574209943109074140) (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13448407667127464283191509353217763564672644882777598941601704702752855910359131864198322936397964344759507400124337149574209943109074140 : Int) * (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) = (-26896815334254928566383018706435527129345289765555197883203409405505711820718263728396645872795928689519014800248674299148419886218148280 : Int) * 1 * 253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) = N3.frac (-26896815334254928566383018706435527129345289765555197883203409405505711820718263728396645872795928689519014800248674299148419886218148280) (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14384126521717746951921434209846682648023061007321952374096716740177989482964268132543647855611274870077149396753776457158441419927183738245710687459833460482927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110510212305 : Int) * (3317637711503971606158576230043710573114980453269665263732348067367360356949809492651959323815679213701283980417935182869902587890625 : Int) * (14384126521717746951921434209846682648023061007321952374096716740177989482964268132543647855611274870077149396753776457158441419927183738245710687459833460482927 : Int) = (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 2088513043247 * 6887257213081524633930810278049947763407251993762320560062417365445475167999339023542699089955469430534051229007271181113540902216017013113934613441 := rfl
  have hBridge32 : ((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) = N3.frac (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625) (14384126521717746951921434209846682648023061007321952374096716740177989482964268132543647855611274870077149396753776457158441419927183738245710687459833460482927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2088513043247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-110510212305 : Int) * (-110510212305 : Int) * (4361886731812845292303009 : Int) = (12212507023696173413025 : Int) * 2088513043247 * 2088513043247 := rfl
  have hBridge37 : (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) = N3.frac (12212507023696173413025) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082P02LogY ^ 2) = (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogY) := pow_two q11EdgeS002G037082P02LogY
  have hBridge39 : (q11EdgeS002G037082P02LogY ^ 2) = N3.frac (12212507023696173413025) (4361886731812845292303009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4361886731812845292303009 - (12212507023696173413025 : Int) * 1) * (4361886731812845292303009 : Int) = (4349674224789149118889984 : Int) * 1 * 4361886731812845292303009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2)) = N3.frac (4349674224789149118889984) (4361886731812845292303009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14384126521717746951921434209846682648023061007321952374096716740177989482964268132543647855611274870077149396753776457158441419927183738245710687459833460482927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4361886731812845292303009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14343853525884312349591789485419018372820957367510540535658581311203039406648041090919415068474098646846327445508916071456501470002231685602859696697374620516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4349674224789149118889984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 4361886731812845292303009 * (14343853525884312349591789485419018372820957367510540535658581311203039406648041090919415068474098646846327445508916071456501470002231685602859696697374620516352 : Int) = (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 14384126521717746951921434209846682648023061007321952374096716740177989482964268132543647855611274870077149396753776457158441419927183738245710687459833460482927 * (4349674224789149118889984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))) = N3.frac (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625) (14343853525884312349591789485419018372820957367510540535658581311203039406648041090919415068474098646846327445508916071456501470002231685602859696697374620516352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14343853525884312349591789485419018372820957367510540535658581311203039406648041090919415068474098646846327445508916071456501470002231685602859696697374620516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * (7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 : Int) = (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 1 * 14343853525884312349591789485419018372820957367510540535658581311203039406648041090919415068474098646846327445508916071456501470002231685602859696697374620516352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2)))) = N3.frac (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625) (7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G037082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((61812588467 : Int) * 1099511627776 - (989001415471 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989001415471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (989001415471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (989001415471 : Int) = (1 : Int) * 1099511627776 * (989001415471 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) / q11EdgeS002G037082P02LogDown) = N3.frac (1) (989001415471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26896815334254928566383018706435527129345289765555197883203409405505711820718263728396645872795928689519014800248674299148419886218148280 : Int) * 7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 - (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931) * (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) = (-58496192194161130806794972773348783280235481540318399995255451138499994359202815235640838884111334046807683597459052511553142335893362161649909106951191683241885 : Int) * 253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 * 7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) = N3.frac (-58496192194161130806794972773348783280235481540318399995255451138499994359202815235640838884111334046807683597459052511553142335893362161649909106951191683241885) (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58496192194161130806794972773348783280235481540318399995255451138499994359202815235640838884111334046807683597459052511553142335893362161649909106951191683241885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) * (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Int) = (337156645442422663368296558115550872011998915728367666924947221740970752204619393279065646008642536585289222037746673236797890098224950652547760338052112581115391156179561197759 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogK : Rat) * L2.lo)) = N3.frac (337156645442422663368296558115550872011998915728367666924947221740970752204619393279065646008642536585289222037746673236797890098224950652547760338052112581115391156179561197759) (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26896815334254928566383018706435527129345289765555197883203409405505711820718263728396645872795928689519014800248674299148419886218148280 : Int) * 7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 + (366632847849378243047276104678656974864909715066755839711345601620923435473964029262272362349094952593904357527081479688681934182461890869140625 : Int) * 253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931) * (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) = (-58496192194161074345336403969099353999715361027144270799159330858100678811980165613431775893650827656863881836836353050282083165345490104632045007819997835585635 : Int) * 253921711009663411612835940877327573570560886771426375091239409842539084255478097582407456300341862143179109982792978315143222127721676931 * 7171926762942156174795894742709509186410478683755270267829290655601519703324020545459707534237049323423163722754458035728250735001115842801429848348687310258176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) = N3.frac (-58496192194161074345336403969099353999715361027144270799159330858100678811980165613431775893650827656863881836836353050282083165345490104632045007819997835585635) (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989001415471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58496192194161074345336403969099353999715361027144270799159330858100678811980165613431775893650827656863881836836353050282083165345490104632045007819997835585635 : Int) * 989001415471 + (1 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) * (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) = (-58496192193602694597736599812762756506016027151245599205144592780256863243913582124674493621414930471708544901655709339896683887469277716487595401466629439514723 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 * 989001415471 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) / q11EdgeS002G037082P02LogDown)) = N3.frac (-58496192193602694597736599812762756506016027151245599205144592780256863243913582124674493621414930471708544901655709339896683887469277716487595401466629439514723) (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-58496192193602694597736599812762756506016027151245599205144592780256863243913582124674493621414930471708544901655709339896683887469277716487595401466629439514723 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552) * (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Int) = (337156645442688946503788334430324011405394350193513762775328153631239765960672814238504436948454387485510061374178104419403455008030377718713905814715098422636931891732204900161 : Int) * 552238360746546025459283895188632207353606858649155810622855380481317017155949582000397480136252797903583606652093268751075306595085919895710098322848922889879552 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) / q11EdgeS002G037082P02LogDown)) + ((q11EdgeS002G037082P02LogK : Rat) * L2.hi)) = N3.frac (337156645442688946503788334430324011405394350193513762775328153631239765960672814238504436948454387485510061374178104419403455008030377718713905814715098422636931891732204900161) (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407780315826 : Int) * 263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 ≤ (337156645442422663368296558115550872011998915728367666924947221740970752204619393279065646008642536585289222037746673236797890098224950652547760338052112581115391156179561197759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164633511965455764100067477805623681916551911980405279011731503253156189880698806283186904598548034249269070592834716904860363726663543975391707532179692041943973889406333353984 rfl
  have hInt115 : (337156645442422663368296558115550872011998915728367666924947221740970752204619393279065646008642536585289222037746673236797890098224950652547760338052112581115391156179561197759 : Int) * 1099511627776 < ((1407780315826 : Int)+1) * 263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98694258623679418022775260912710614955399600665867289987966840253331187837248954298972843543814940825300443992704752218539040129178054485621179622804268534056026110593666646015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogK : Rat) * L2.lo))) = N3.frac (1407780315826) 1099511627776 := root129_rdn_cert (1407780315826 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407780315828 : Int)-1) * 263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 < (337156645442688946503788334430324011405394350193513762775328153631239765960672814238504436948454387485510061374178104419403455008030377718713905814715098422636931891732204900161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194087145130180716095121789681252757464116185437790082353505089199101464888651743370916182933411075851394154603264618717652696830008614223717803556986154180923606057584674471935 rfl
  have hInt119 : (337156645442688946503788334430324011405394350193513762775328153631239765960672814238504436948454387485510061374178104419403455008030377718713905814715098422636931891732204900161 : Int) * 1099511627776 ≤ (1407780315828 : Int) * 263327770589135182122842738718334296871951512646272568999698343506487377717947760582159748142362975074569514585539469123399403855841598461012887154983960576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69240625458954466027720949037081539407835327208482486646193254307385912829296017211243565208951899223175359982274850405746707025832984237295083597997806395076393942415325528064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) / q11EdgeS002G037082P02LogDown)) + ((q11EdgeS002G037082P02LogK : Rat) * L2.hi))) = N3.frac (1407780315828) 1099511627776 := root129_rup_cert (1407780315828 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082P02LogPositive.lo = N3.frac (703890157913) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G037082P02LogPositive.hi = N3.frac (351945078957) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407780315826 : Int) * 549755813888 = (703890157913 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogK : Rat) * L2.lo))) = q11EdgeS002G037082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407780315828 : Int) * 274877906944 = (351945078957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082P02LogY * q11EdgeS002G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P02LogY) * q11EdgeS002G037082P02LogP6) / ((1 : Rat) - (q11EdgeS002G037082P02LogY ^ 2))))) + ((q11EdgeS002G037082P02LogUp - q11EdgeS002G037082P02LogDown) / q11EdgeS002G037082P02LogDown)) + ((q11EdgeS002G037082P02LogK : Rat) * L2.hi))) = q11EdgeS002G037082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082P02LogValue : QI := ⟨((703890157913 : Rat) / 549755813888), ((351945078957 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082P02LogValue_exact : logI q11EdgeS002G037082P02LogArgument = q11EdgeS002G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P02LogArgument q11EdgeS002G037082P02LogK q11EdgeS002G037082P02LogPositive q11EdgeS002G037082P02LogValue q11EdgeS002G037082P02LogK_exact q11EdgeS002G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02LogArgument = N3.frac (91424209947251838096650814114805357029118601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (91424209947251838096650814114805357029118601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91424209947251838096650814114805357029118600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P02LogPositive.lo = N3.frac (703890157913) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G037082P02LogPositive.hi = N3.frac (351945078957) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G037082P02LogValue.lo = N3.frac (703890157913) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G037082P02LogValue.hi = N3.frac (351945078957) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (703890157913 : Int) * 549755813888 = (703890157913 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G037082P02LogPositive.lo = q11EdgeS002G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351945078957 : Int) * 274877906944 = (351945078957 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G037082P02LogPositive.hi = q11EdgeS002G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P02AtanMagnitude : Rat := ((9505452199907450341949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082P02AtanReduced : Rat := ((1034692428950000000000 : Rat) / 9505452199907450341949)
def q11EdgeS002G037082P02AtanRatio : Rat := ((1034692428950000000000 : Rat) / 9505452199907450341949)
def q11EdgeS002G037082P02AtanDown : Rat := ((29921152957 : Rat) / 274877906944)
def q11EdgeS002G037082P02AtanUp : Rat := ((119684611829 : Rat) / 1099511627776)
def q11EdgeS002G037082P02AtanIndex : Nat := 0
theorem q11EdgeS002G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P02AtanArgument = q11EdgeS002G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P02AtanArgument = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (9505452199907450341949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505452199907450341949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P02AtanMagnitude = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9505452199907450341949 : Int) * 1034692428950000000000 = (9505452199907450341949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P02AtanArgument = q11EdgeS002G037082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P02AtanMagnitude = q11EdgeS002G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P02AtanMagnitude = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (9505452199907450341949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8470759770957450341948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (9505452199907450341949 : Int) = (1034692428950000000000 : Int) * 1 * (9505452199907450341949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P02AtanMagnitude) = N3.frac (1034692428950000000000) (9505452199907450341949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P02AtanReduced = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hInt14 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 9505452199907450341949 = (1034692428950000000000 : Int) * 9505452199907450341949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P02AtanMagnitude) = q11EdgeS002G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P02AtanIndex_exact : atIdx q11EdgeS002G037082P02AtanReduced = q11EdgeS002G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P02AtanReduced = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9505452199907450341949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9505452199907450341948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 9505452199907450341949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227912768307450341948 rfl
  have hBridge13 : q11EdgeS002G037082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082P02AtanIndex]
theorem q11EdgeS002G037082P02AtanRatio_exact : (q11EdgeS002G037082P02AtanReduced - (q11EdgeS002G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P02AtanReduced * ((q11EdgeS002G037082P02AtanIndex : Rat) / 4)) = q11EdgeS002G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P02AtanReduced = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 9505452199907450341949) * (9505452199907450341949 : Int) = (1034692428950000000000 : Int) * 9505452199907450341949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082P02AtanReduced - ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (9505452199907450341949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9505452199907450341949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082P02AtanReduced * ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P02AtanReduced * ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (9505452199907450341949 : Int) = (1034692428950000000000 : Int) * 9505452199907450341949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P02AtanReduced - ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P02AtanReduced * ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (9505452199907450341949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P02AtanRatio = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hInt35 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9505452199907450341949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 9505452199907450341949 = (1034692428950000000000 : Int) * 9505452199907450341949 := rfl
  have hBridge38 : ((q11EdgeS002G037082P02AtanReduced - ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P02AtanReduced * ((q11EdgeS002G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P02AtanDown_exact : rdn q11EdgeS002G037082P02AtanRatio = q11EdgeS002G037082P02AtanDown := by
  have hBridge1 : q11EdgeS002G037082P02AtanRatio = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hInt2 : 0 < (9505452199907450341949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119684611828 : Int) * 9505452199907450341949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6785874813848070027228 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((119684611828 : Int)+1) * 9505452199907450341949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2719577386059380314720 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P02AtanRatio) = N3.frac (119684611828) 1099511627776 := root129_rdn_cert (119684611828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119684611828 : Int) * 274877906944 = (29921152957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P02AtanRatio) = q11EdgeS002G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P02AtanUp_exact : rup q11EdgeS002G037082P02AtanRatio = q11EdgeS002G037082P02AtanUp := by
  have hBridge1 : q11EdgeS002G037082P02AtanRatio = N3.frac (1034692428950000000000) (9505452199907450341949) := rfl
  have hInt2 : 0 < (9505452199907450341949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119684611829 : Int)-1) * 9505452199907450341949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6785874813848070027227 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (119684611829 : Int) * 9505452199907450341949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2719577386059380314721 rfl
  have hBridge5 : (rup q11EdgeS002G037082P02AtanRatio) = N3.frac (119684611829) 1099511627776 := root129_rup_cert (119684611829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P02AtanUp = N3.frac (119684611829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119684611829 : Int) * 1099511627776 = (119684611829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P02AtanRatio) = q11EdgeS002G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P02AtanH0 : Rat := ((8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G037082P02AtanH1 : Rat := ((37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G037082P02AtanH2 : Rat := ((296424974702275322689036278374528902560248004660385747530047063744515453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G037082P02AtanH3 : Rat := ((560031909537233573517347386794991076630141081839 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G037082P02AtanH4 : Rat := ((823079022436571849015855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P02AtanP1 : Rat := ((895275394276189843849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G037082P02AtanP2 : Rat := ((801518031596387178617704732857335003134801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G037082P02AtanP3 : Rat := ((717579371756931120302278003139484882556155814496676613687689049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G037082P02AtanP4 : Rat := ((642431154974147115594293665257970360553587985428383845389382130756813240496977309601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G037082P02AtanP5 : Rat := ((575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G037082P02AtanP6 : Rat := ((514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G037082P02AtanH6_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 6 0 = q11EdgeS002G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P02AtanH5_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 5 1 = q11EdgeS002G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-895275394276189843849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH6)) = q11EdgeS002G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 5 0 q11EdgeS002G037082P02AtanH6 q11EdgeS002G037082P02AtanH5 q11EdgeS002G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1e9fb2d6a274be9 : q11EdgeS002G037082P02AtanH4 = N3.frac (823079022436571849015855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanH4_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 4 2 = q11EdgeS002G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH4 = N3.frac (823079022436571849015855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1e9fb2d6a274be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-895275394276189843849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-895275394276189843849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH5) = N3.frac (-895275394276189843849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-895275394276189843849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823079022436571849015855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH5)) = N3.frac (823079022436571849015855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823079022436571849015855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823079022436571849015855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH5)) = q11EdgeS002G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 4 1 q11EdgeS002G037082P02AtanH5 q11EdgeS002G037082P02AtanH4 q11EdgeS002G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7960b28a54702d1b : q11EdgeS002G037082P02AtanH3 = N3.frac (560031909537233573517347386794991076630141081839) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanH3_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 3 3 = q11EdgeS002G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH3 = N3.frac (560031909537233573517347386794991076630141081839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7960b28a54702d1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH4 = N3.frac (823079022436571849015855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1e9fb2d6a274be9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-895275394276189843849 : Int) * (823079022436571849015855 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-736882396332362768819122443858428196775225895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH4) = N3.frac (-736882396332362768819122443858428196775225895) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-736882396332362768819122443858428196775225895 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560031909537233573517347386794991076630141081839 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH4)) = N3.frac (560031909537233573517347386794991076630141081839) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560031909537233573517347386794991076630141081839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560031909537233573517347386794991076630141081839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH4)) = q11EdgeS002G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 3 2 q11EdgeS002G037082P02AtanH4 q11EdgeS002G037082P02AtanH3 q11EdgeS002G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4946b8f8f994ddc9 : q11EdgeS002G037082P02AtanH2 = N3.frac (296424974702275322689036278374528902560248004660385747530047063744515453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanH2_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 2 4 = q11EdgeS002G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH2 = N3.frac (296424974702275322689036278374528902560248004660385747530047063744515453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4946b8f8f994ddc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH3 = N3.frac (560031909537233573517347386794991076630141081839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7960b28a54702d1b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-895275394276189843849 : Int) * (560031909537233573517347386794991076630141081839 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-501382788618194270846316982068952469808130539348824028085953339758311 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH3) = N3.frac (-501382788618194270846316982068952469808130539348824028085953339758311) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-501382788618194270846316982068952469808130539348824028085953339758311 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296424974702275322689036278374528902560248004660385747530047063744515453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH3)) = N3.frac (296424974702275322689036278374528902560248004660385747530047063744515453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296424974702275322689036278374528902560248004660385747530047063744515453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296424974702275322689036278374528902560248004660385747530047063744515453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH3)) = q11EdgeS002G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 2 3 q11EdgeS002G037082P02AtanH3 q11EdgeS002G037082P02AtanH2 q11EdgeS002G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d160daaefed76c8e : q11EdgeS002G037082P02AtanH1 = N3.frac (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanH1_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 1 5 = q11EdgeS002G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH1 = N3.frac (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d160daaefed76c8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH2 = N3.frac (296424974702275322689036278374528902560248004660385747530047063744515453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4946b8f8f994ddc9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-895275394276189843849 : Int) * (296424974702275322689036278374528902560248004660385747530047063744515453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-265381986099889139692869290240541059312570874247092919033813175718843023494882154194237498597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH2) = N3.frac (-265381986099889139692869290240541059312570874247092919033813175718843023494882154194237498597) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-265381986099889139692869290240541059312570874247092919033813175718843023494882154194237498597 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH2)) = N3.frac (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH2)) = q11EdgeS002G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 1 4 q11EdgeS002G037082P02AtanH2 q11EdgeS002G037082P02AtanH1 q11EdgeS002G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_30e2e30b4b71c5de : q11EdgeS002G037082P02AtanH0 = N3.frac (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanH0_exact : hsum (-q11EdgeS002G037082P02AtanDown ^ 2) 0 6 = q11EdgeS002G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge8 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (-895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P02AtanH0 = N3.frac (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_30e2e30b4b71c5de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P02AtanH1 = N3.frac (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d160daaefed76c8e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-895275394276189843849 : Int) * (37379042856561413734548007031564767356918565040699408992722062328350123396131580176074946009883 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-33464537331074617176173254171522415530625634053164140349926307582952706865344584464555549362014493983092691380759667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH1) = N3.frac (-33464537331074617176173254171522415530625634053164140349926307582952706865344584464555549362014493983092691380759667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-33464537331074617176173254171522415530625634053164140349926307582952706865344584464555549362014493983092691380759667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH1)) = N3.frac (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P02AtanDown ^ 2)) * q11EdgeS002G037082P02AtanH1)) = q11EdgeS002G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P02AtanDown ^ 2) 0 5 q11EdgeS002G037082P02AtanH1 q11EdgeS002G037082P02AtanH0 q11EdgeS002G037082P02AtanH1_exact hBridge33
theorem q11EdgeS002G037082P02AtanP0_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c94b60455f43855b : q11EdgeS002G037082P02AtanP1 = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP1_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP1 = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c94b60455f43855b
  have hBridge2 : q11EdgeS002G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP0 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (895275394276189843849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (895275394276189843849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP0 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 0 q11EdgeS002G037082P02AtanP0 q11EdgeS002G037082P02AtanP1 q11EdgeS002G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0057f6ce771526c : q11EdgeS002G037082P02AtanP2 = N3.frac (801518031596387178617704732857335003134801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP2_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP2 = N3.frac (801518031596387178617704732857335003134801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d0057f6ce771526c
  have hBridge2 : q11EdgeS002G037082P02AtanP1 = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c94b60455f43855b
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (895275394276189843849 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (801518031596387178617704732857335003134801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP1 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (801518031596387178617704732857335003134801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (801518031596387178617704732857335003134801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (801518031596387178617704732857335003134801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP1 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 1 q11EdgeS002G037082P02AtanP1 q11EdgeS002G037082P02AtanP2 q11EdgeS002G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6669c19437fc25d7 : q11EdgeS002G037082P02AtanP3 = N3.frac (717579371756931120302278003139484882556155814496676613687689049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP3_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP3 = N3.frac (717579371756931120302278003139484882556155814496676613687689049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6669c19437fc25d7
  have hBridge2 : q11EdgeS002G037082P02AtanP2 = N3.frac (801518031596387178617704732857335003134801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d0057f6ce771526c
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (801518031596387178617704732857335003134801 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (717579371756931120302278003139484882556155814496676613687689049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP2 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (717579371756931120302278003139484882556155814496676613687689049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (717579371756931120302278003139484882556155814496676613687689049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (717579371756931120302278003139484882556155814496676613687689049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP2 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 2 q11EdgeS002G037082P02AtanP2 q11EdgeS002G037082P02AtanP3 q11EdgeS002G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bc951d5f924688d : q11EdgeS002G037082P02AtanP4 = N3.frac (642431154974147115594293665257970360553587985428383845389382130756813240496977309601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP4_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP4 = N3.frac (642431154974147115594293665257970360553587985428383845389382130756813240496977309601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3bc951d5f924688d
  have hBridge2 : q11EdgeS002G037082P02AtanP3 = N3.frac (717579371756931120302278003139484882556155814496676613687689049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6669c19437fc25d7
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (717579371756931120302278003139484882556155814496676613687689049 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (642431154974147115594293665257970360553587985428383845389382130756813240496977309601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP3 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (642431154974147115594293665257970360553587985428383845389382130756813240496977309601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642431154974147115594293665257970360553587985428383845389382130756813240496977309601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (642431154974147115594293665257970360553587985428383845389382130756813240496977309601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP3 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 3 q11EdgeS002G037082P02AtanP3 q11EdgeS002G037082P02AtanP4 q11EdgeS002G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a720ae7abe5a909 : q11EdgeS002G037082P02AtanP5 = N3.frac (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP5_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP5 = N3.frac (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a720ae7abe5a909
  have hBridge2 : q11EdgeS002G037082P02AtanP4 = N3.frac (642431154974147115594293665257970360553587985428383845389382130756813240496977309601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3bc951d5f924688d
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642431154974147115594293665257970360553587985428383845389382130756813240496977309601 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP4 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP4 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 4 q11EdgeS002G037082P02AtanP4 q11EdgeS002G037082P02AtanP5 q11EdgeS002G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8bda331d1616f179 : q11EdgeS002G037082P02AtanP6 = N3.frac (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanP6_exact : (q11EdgeS002G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P02AtanP6 = N3.frac (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8bda331d1616f179
  have hBridge2 : q11EdgeS002G037082P02AtanP5 = N3.frac (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4a720ae7abe5a909
  have hBridge3 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29921152957 : Int) * (29921152957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (895275394276189843849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P02AtanDown ^ 2) = (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanDown) := pow_two q11EdgeS002G037082P02AtanDown
  have hBridge10 : (q11EdgeS002G037082P02AtanDown ^ 2) = N3.frac (895275394276189843849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (575152805564787579103687216803475246427984251952028300856361992160393101366663265747811104089196318494249 : Int) * (895275394276189843849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P02AtanP5 * (q11EdgeS002G037082P02AtanDown ^ 2)) = N3.frac (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P02AtanP5 * (q11EdgeS002G037082P02AtanDown ^ 2)) = q11EdgeS002G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P02AtanDown ^ 2) 5 q11EdgeS002G037082P02AtanP5 q11EdgeS002G037082P02AtanP6 q11EdgeS002G037082P02AtanP5_exact hBridge19
def q11EdgeS002G037082P02AtanSeries : QI := ⟨((249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Rat) / (45045 * 2 ^ 494)), ((249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G037082P02AtanShifted : QI := ⟨((249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Rat) / (45045 * 2 ^ 494)), ((249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G037082P02AtanPositive : QI := ⟨((64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Rat) / (859165191650390625 * 2 ^ 494)), ((64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G037082P02AtanValue : QI := ⟨((1607893591073 : Rat) / 1099511627776), ((1607893591075 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4d8c3d0726b3edfc : q11EdgeS002G037082P02AtanSeries.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b719bdfd148d2b0 : q11EdgeS002G037082P02AtanSeries.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanSeries_exact : atser q11EdgeS002G037082P02AtanRatio = q11EdgeS002G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P02AtanRatio q11EdgeS002G037082P02AtanDown q11EdgeS002G037082P02AtanUp q11EdgeS002G037082P02AtanH0 q11EdgeS002G037082P02AtanP6 q11EdgeS002G037082P02AtanSeries
    q11EdgeS002G037082P02AtanDown_exact q11EdgeS002G037082P02AtanUp_exact q11EdgeS002G037082P02AtanH0_exact q11EdgeS002G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02AtanDown = N3.frac (29921152957) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G037082P02AtanUp = N3.frac (119684611829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P02AtanH0 = N3.frac (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_30e2e30b4b71c5de
  have hBridge7 : q11EdgeS002G037082P02AtanP6 = N3.frac (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8bda331d1616f179
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29921152957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29921152957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29921152957 : Int) * (8499532429575604787233006367515828949131955401707009153677625982774011414274520088569846486461500049479092682770060173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (254315809888313501434580224321396074105625809950977799786187366099218642690971808757867564099423572672127000334742448896426881561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) = N3.frac (254315809888313501434580224321396074105625809950977799786187366099218642690971808757867564099423572672127000334742448896426881561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29921152957 : Int) * (514920154771071955966612679601996829604149931023629171718791789790368256613918926536613846712082584235231676781938302114524401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) = N3.frac (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat)) = N3.frac (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((254315809888313501434580224321396074105625809950977799786187366099218642690971808757867564099423572672127000334742448896426881561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) - ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat))) = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((254315809888313501434580224321396074105625809950977799786187366099218642690971808757867564099423572672127000334742448896426881561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15407004711547357313330186771546981021214835848119008028245187733553399571502495096099269168316374542918203869323961472505561133629803757 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (249802270989580822131342880153182752906904374352664852562875796856166865680133389248025753953480353627359430074162547454176100681132228432422610498384853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) + ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat))) = N3.frac (249802270989580822131342880153182752906904374352664852562875796856166865680133389248025753953480353627359430074162547454176100681132228432422610498384853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((119684611829 : Int) * 274877906944 - (29921152957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G037082P02AtanUp - q11EdgeS002G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((249802270989580822131342880153182752906904374352664852562875796856166865680133389248025753953480353627359430074162547454176100681132228432422610498384853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) + ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P02AtanUp - q11EdgeS002G037082P02AtanDown)) = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082P02AtanSeries.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d8c3d0726b3edfc
  have hBridge52 : q11EdgeS002G037082P02AtanSeries.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b719bdfd148d2b0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) - ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat))) = q11EdgeS002G037082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanH0) + ((q11EdgeS002G037082P02AtanDown * q11EdgeS002G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P02AtanUp - q11EdgeS002G037082P02AtanDown)) = q11EdgeS002G037082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43d0026636162c23 : q11EdgeS002G037082P02AtanShifted.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6205ef559965e7cf : q11EdgeS002G037082P02AtanShifted.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanShifted_exact : atanS q11EdgeS002G037082P02AtanReduced = q11EdgeS002G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P02AtanReduced q11EdgeS002G037082P02AtanRatio q11EdgeS002G037082P02AtanIndex q11EdgeS002G037082P02AtanSeries q11EdgeS002G037082P02AtanShifted
    q11EdgeS002G037082P02AtanIndex_exact q11EdgeS002G037082P02AtanRatio_exact q11EdgeS002G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02AtanSeries.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d8c3d0726b3edfc
  have hBridge5 : q11EdgeS002G037082P02AtanSeries.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b719bdfd148d2b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082P02AtanSeries.lo) = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082P02AtanSeries.hi) = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082P02AtanShifted.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43d0026636162c23
  have hBridge17 : q11EdgeS002G037082P02AtanShifted.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6205ef559965e7cf
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082P02AtanSeries.lo) = q11EdgeS002G037082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082P02AtanSeries.hi) = q11EdgeS002G037082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3031b95ab6e80e6d : q11EdgeS002G037082P02AtanPositive.lo = N3.frac (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_700bb744541182e3 : q11EdgeS002G037082P02AtanPositive.hi = N3.frac (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P02AtanPositive_exact : atanP q11EdgeS002G037082P02AtanMagnitude = q11EdgeS002G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P02AtanMagnitude q11EdgeS002G037082P02AtanReduced q11EdgeS002G037082P02AtanShifted q11EdgeS002G037082P02AtanPositive
    q11EdgeS002G037082P02AtanReduced_exact q11EdgeS002G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02AtanMagnitude = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (9505452199907450341949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8470759770957450341948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P02AtanShifted.lo = N3.frac (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43d0026636162c23
  have hBridge24 : q11EdgeS002G037082P02AtanShifted.hi = N3.frac (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6205ef559965e7cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (249802270991676210952840199345809587526188544864662278168774052345791168145547270638942106558678963283641124782046358512464373320173256664765711117874133 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P02AtanShifted.hi) = N3.frac (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (249802270989474051588691856967001374712577553774187833750448332130531126529139864188995241662464385692022997598580124301361685628127764893766555958348843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P02AtanShifted.lo) = N3.frac (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P02AtanPositive.lo = N3.frac (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3031b95ab6e80e6d
  have hBridge46 : q11EdgeS002G037082P02AtanPositive.hi = N3.frac (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_700bb744541182e3
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P02AtanShifted.hi) = q11EdgeS002G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P02AtanShifted.lo) = q11EdgeS002G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P02AtanValue_exact : atanI q11EdgeS002G037082P02AtanArgument = q11EdgeS002G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P02AtanArgument q11EdgeS002G037082P02AtanMagnitude q11EdgeS002G037082P02AtanPositive q11EdgeS002G037082P02AtanValue
    q11EdgeS002G037082P02AtanMagnitude_exact q11EdgeS002G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02AtanArgument = N3.frac (9505452199907450341949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (9505452199907450341949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505452199907450341949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P02AtanPositive.lo = N3.frac (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3031b95ab6e80e6d
  have hBridge10 : q11EdgeS002G037082P02AtanPositive.hi = N3.frac (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_700bb744541182e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1607893591073 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25805389932003511132901241927848840937705358976852499517976217272294835209079811345064794313802484609638171082528823409574897497772451725826054368411384978296052645888 rfl
  have hInt13 : (64261670244079140364750597930110147883778292318576836519264067386566262477794883014319468932522362430308382592775691747458151657016942658283124032092751541565313696063 : Int) * 1099511627776 < ((1607893591073 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18138098645803948261656272827161526638058892065754883447789634367181686658150295641909952065102201590641330202584852005526806897375529777805770937188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P02AtanPositive.lo) = N3.frac (1607893591073) 1099511627776 := root129_rdn_cert (1607893591073 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1607893591075 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28044530744202180184073452897862427653320664066974537916374377471961695948018124760217155617085356104335735840358379002763170352251610093787692100906226466087675887615 rfl
  have hInt17 : (64261670244121143221494751224645765167582954569828283857675529484508105728385877465119903011589168208003306663099975810232595422217182432968327133374622621263648603841 : Int) * 1099511627776 ≤ (1607893591075 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15898957833605279210484061857147939922443586975632845049391474167514825919211982226757590761819330095943765444755296412338534042896371409844133204693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G037082P02AtanPositive.hi) = N3.frac (1607893591075) 1099511627776 := root129_rup_cert (1607893591075 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P02AtanValue.lo = N3.frac (1607893591073) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082P02AtanValue.hi = N3.frac (1607893591075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607893591073 : Int) * 1099511627776 = (1607893591073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P02AtanPositive.lo) = q11EdgeS002G037082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607893591075 : Int) * 1099511627776 = (1607893591075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P02AtanPositive.hi) = q11EdgeS002G037082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P02 : EV := ⟨⟨((-207990108773 : Rat) / 549755813888), ((-415980217543 : Rat) / 1099511627776)⟩, ⟨((703890157913 : Rat) / 1099511627776), ((351945078957 : Rat) / 549755813888)⟩, ⟨((1607893591073 : Rat) / 1099511627776), ((1607893591075 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082P02AtU_exact : edge q11EdgeS002G037082P02U q11EdgeS002G037082Y = q11EdgeS002G037082P02 := by
  refine q11Edge082_exact q11EdgeS002G037082P02U q11EdgeS002G037082Y q11EdgeS002G037082P02LogArgument q11EdgeS002G037082P02AtanArgument q11EdgeS002G037082P02LogValue q11EdgeS002G037082P02AtanValue q11EdgeS002G037082P02
    q11EdgeS002G037082P02LogArgument_exact q11EdgeS002G037082P02AtanArgument_exact q11EdgeS002G037082P02LogValue_exact q11EdgeS002G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P02U = N3.frac (9505452199907450341949) (5040830206232774005000) := rfl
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
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (9505452199907450341949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9505452199907450341949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P02LogValue.lo = N3.frac (703890157913) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G037082P02LogValue.hi = N3.frac (351945078957) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (703890157913 : Int) * (1099511627776 : Int) = (703890157913 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) = N3.frac (703890157913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (351945078957 : Int) * (549755813888 : Int) = (351945078957 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) = N3.frac (351945078957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P02AtanValue.lo = N3.frac (1607893591073) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082P02AtanValue.hi = N3.frac (1607893591075) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((703890157913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-395621469863 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-395621469863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9505452199907450341949 : Int) * (-395621469863 : Int) * (5542451425397427126997488762880000 : Int) = (-3760560971039872416846545348182987 : Int) * 5040830206232774005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3760560971039872416846545348182987) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1607893591073 : Int) * (8660080352183479885933576192 : Int) = (2599492695688219385567734375 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.lo) = N3.frac (2599492695688219385567734375) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3760560971039872416846545348182987 : Int) * 8660080352183479885933576192 + (2599492695688219385567734375 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-2096885645799412010083195348182987 : Int) * 5542451425397427126997488762880000 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.lo)) = N3.frac (-2096885645799412010083195348182987) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((351945078957 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197810734931 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-197810734931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9505452199907450341949 : Int) * (-197810734931 : Int) * (2771225712698713563498744381440000 : Int) = (-1880280485515183482323318948920519 : Int) * 5040830206232774005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1880280485515183482323318948920519) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1607893591075 : Int) * (8660080352183479885933576192 : Int) = (2599492695691452799408203125 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.hi) = N3.frac (2599492695691452799408203125) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1880280485515183482323318948920519 : Int) * 8660080352183479885933576192 + (2599492695691452799408203125 : Int) * 2771225712698713563498744381440000) * (2771225712698713563498744381440000 : Int) = (-1048442822893918586512693948920519 : Int) * 2771225712698713563498744381440000 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.hi)) = N3.frac (-1048442822893918586512693948920519) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-415980217546 : Int) * 5542451425397427126997488762880000 ≤ (-2096885645799412010083195348182987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1919049806838902914445689212633088 rfl
  have hInt80 : (-2096885645799412010083195348182987 : Int) * 1099511627776 < ((-415980217546 : Int)+1) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3623401618558524212551799550246911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.lo))) = N3.frac (-415980217546) 1099511627776 := root129_rdn_cert (-415980217546 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771225712698713563498744381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-415980217543 : Int)-1) * 2771225712698713563498744381440000 < (-1048442822893918586512693948920519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1780407445357942497753672246624255 rfl
  have hInt84 : (-1048442822893918586512693948920519 : Int) * 1099511627776 ≤ (-415980217543 : Int) * 2771225712698713563498744381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 990818267340771065745072134815744 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.hi))) = N3.frac (-415980217543) 1099511627776 := root129_rup_cert (-415980217543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P02.g.lo = N3.frac (-207990108773) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-415980217546 : Int) * 549755813888 = (-207990108773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.lo))) = q11EdgeS002G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P02.g.hi = N3.frac (-415980217543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-415980217543 : Int) * 1099511627776 = (-415980217543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P02AtanValue.hi))) = q11EdgeS002G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P02.l.lo = N3.frac (703890157913) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (703890157913 : Int) * 1099511627776 = (703890157913 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.lo) = q11EdgeS002G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P02.l.hi = N3.frac (351945078957) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (351945078957 : Int) * 549755813888 = (351945078957 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P02LogValue.hi) = q11EdgeS002G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P02.a.lo = N3.frac (1607893591073) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607893591073 : Int) * 1099511627776 = (1607893591073 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082P02AtanValue.lo = q11EdgeS002G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P02.a.hi = N3.frac (1607893591075) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607893591075 : Int) * 1099511627776 = (1607893591075 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082P02AtanValue.hi = q11EdgeS002G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P02_exact : edge (q11EdgeS002G037082X - pinnedEdge 2) q11EdgeS002G037082Y = q11EdgeS002G037082P02 := by
  rw [q11EdgeS002G037082P02U_exact]
  exact q11EdgeS002G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
