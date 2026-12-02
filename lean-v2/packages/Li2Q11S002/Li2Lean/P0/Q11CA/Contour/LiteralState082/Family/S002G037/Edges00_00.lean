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
def q11EdgeS002G037082P00U : Rat := ((10765659751465643843199 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082P00LogArgument : Rat := ((116970018306853759161376182955607134898553601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082P00AtanArgument : Rat := ((10765659751465643843199 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082P00U_exact : q11EdgeS002G037082X - pinnedEdge 0 = q11EdgeS002G037082P00U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (8 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (10765659751465643843199 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 0) = N3.frac (10765659751465643843199) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P00U = N3.frac (10765659751465643843199) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10765659751465643843199 : Int) * 5040830206232774005000 = (10765659751465643843199 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 0) = q11EdgeS002G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P00LogArgument_exact : q11EdgeS002G037082P00U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P00LogArgument := by
  have hBridge1 : q11EdgeS002G037082P00U = N3.frac (10765659751465643843199) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10765659751465643843199 : Int) * (10765659751465643843199 : Int) * (25409969168068750907205373797403740025000000 : Int) = (115899429884327308363273682955607134898553601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082P00U * q11EdgeS002G037082P00U) = N3.frac (115899429884327308363273682955607134898553601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00U ^ 2) = (q11EdgeS002G037082P00U * q11EdgeS002G037082P00U) := pow_two q11EdgeS002G037082P00U
  have hBridge8 : (q11EdgeS002G037082P00U ^ 2) = N3.frac (115899429884327308363273682955607134898553601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115899429884327308363273682955607134898553601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P00U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P00LogArgument = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 = (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P00U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P00AtanArgument_exact : q11EdgeS002G037082P00U / q11EdgeS002G037082Y = q11EdgeS002G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P00U = N3.frac (10765659751465643843199) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10765659751465643843199 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (10765659751465643843199 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P00U / q11EdgeS002G037082Y) = N3.frac (10765659751465643843199) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P00AtanArgument = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10765659751465643843199 : Int) * 1034692428950000000000 = (10765659751465643843199 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P00U / q11EdgeS002G037082Y) = q11EdgeS002G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P00LogK : Int := 2
def q11EdgeS002G037082P00LogDown : Rat := ((632674396311 : Rat) / 549755813888)
def q11EdgeS002G037082P00LogUp : Rat := ((1265348792623 : Rat) / 1099511627776)
def q11EdgeS002G037082P00LogY : Rat := ((82918582423 : Rat) / 1182430210199)
theorem q11EdgeS002G037082P00LogK_exact : logRed q11EdgeS002G037082P00LogArgument = q11EdgeS002G037082P00LogK := by
  have hBridge1 : q11EdgeS002G037082P00LogArgument = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7297286927419270711821401822564581906593599 : Int) * 116970018306853759161376182955607134898553601 + (33591689145503620194045549878065286548826001 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P00LogArgument.num = (116970018306853759161376182955607134898553601 : Int) ∧ q11EdgeS002G037082P00LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-7297286927419270711821401822564581906593599) (33591689145503620194045549878065286548826001) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116970018306853759161376182955607134898553601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116970018306853759161376182955607134898553601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116970018306853759161376182955607134898553601 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116970018306853759161376182955607134898553601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P00LogArgument / pow2z (2 : Int)) = N3.frac (116970018306853759161376182955607134898553601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116970018306853759161376182955607134898553601 : Int) * 3 ≤ (4 : Int) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55649451768538737031157431891638435704339197 rfl
  have hBridge42 : (q11EdgeS002G037082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101639876672275003628821495189614960100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101639876672275003628821495189614960099999999 rfl
  have hInt45 : (2 : Int) * 101639876672275003628821495189614960100000000 ≤ (116970018306853759161376182955607134898553601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147630301576011270226485558487591484495660803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116970018306853759161376182955607134898553601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G037082P00LogDown_exact : rdn (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK) = q11EdgeS002G037082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogArgument = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116970018306853759161376182955607134898553601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK) = N3.frac (116970018306853759161376182955607134898553601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265348792622 : Int) * 101639876672275003628821495189614960100000000 ≤ (116970018306853759161376182955607134898553601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45137169029452010857116923064582081296421376 rfl
  have hInt18 : (116970018306853759161376182955607134898553601 : Int) * 1099511627776 < ((1265348792622 : Int)+1) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56502707642822992771704572125032878803578623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK)) = N3.frac (1265348792622) 1099511627776 := root129_rdn_cert (1265348792622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P00LogDown = N3.frac (632674396311) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265348792622 : Int) * 549755813888 = (632674396311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK)) = q11EdgeS002G037082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P00LogUp_exact : rup (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK) = q11EdgeS002G037082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogArgument = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116970018306853759161376182955607134898553601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (116970018306853759161376182955607134898553601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK) = N3.frac (116970018306853759161376182955607134898553601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265348792623 : Int)-1) * 101639876672275003628821495189614960100000000 < (116970018306853759161376182955607134898553601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45137169029452010857116923064582081296421375 rfl
  have hInt18 : (116970018306853759161376182955607134898553601 : Int) * 1099511627776 ≤ (1265348792623 : Int) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56502707642822992771704572125032878803578624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK)) = N3.frac (1265348792623) 1099511627776 := root129_rup_cert (1265348792623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P00LogUp = N3.frac (1265348792623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265348792623 : Int) * 1099511627776 = (1265348792623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P00LogArgument / pow2z q11EdgeS002G037082P00LogK)) = q11EdgeS002G037082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P00LogY_exact : logCoordinate q11EdgeS002G037082P00LogDown = q11EdgeS002G037082P00LogY := by
  have hBridge1 : q11EdgeS002G037082P00LogDown = N3.frac (632674396311) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((632674396311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (82918582423 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P00LogDown - (1 : Rat)) = N3.frac (82918582423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((632674396311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182430210199 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P00LogDown + (1 : Rat)) = N3.frac (1182430210199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82918582423 : Int) * 549755813888 * (1182430210199 : Int) = (82918582423 : Int) * 549755813888 * (1182430210199 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P00LogDown - (1 : Rat)) / (q11EdgeS002G037082P00LogDown + (1 : Rat))) = N3.frac (82918582423) (1182430210199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P00LogDown = ((q11EdgeS002G037082P00LogDown - (1 : Rat)) / (q11EdgeS002G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P00LogDown = N3.frac (82918582423) (1182430210199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt23 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82918582423 : Int) * 1182430210199 = (82918582423 : Int) * 1182430210199 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P00LogDown = q11EdgeS002G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P00LogH0 : Rat := ((2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564 : Rat) / 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495)
def q11EdgeS002G037082P00LogH1 : Rat := ((632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661 : Rat) / 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495)
def q11EdgeS002G037082P00LogH2 : Rat := ((271529456582784084287935982880294083375212377571291512709117836590635217824 : Rat) / 1352876962552001235021716113980329468773610313538424047304121382269572706495)
def q11EdgeS002G037082P00LogH3 : Rat := ((27752607900235868179640333639691761993334838551545 : Rat) / 193525083249848562383748364108782082183466988520899)
def q11EdgeS002G037082P00LogH4 : Rat := ((15441432643703123160773972 : Rat) / 138415978997133881038340499)
def q11EdgeS002G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P00LogP1 : Rat := ((6875491311039844550929 : Rat) / 1398141201991251323619601)
def q11EdgeS002G037082P00LogP2 : Rat := ((47272380768184400448407660544076733674763041 : Rat) / 1954798820705541034179276405139212951348151399201)
def q11EdgeS002G037082P00LogP3 : Rat := ((325020843223818897311824377343167024365596597643624816309131415089 : Rat) / 2733084772832325727316598210061271654088101643511967772331558348019338801)
def q11EdgeS002G037082P00LogP4 : Rat := ((2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681 : Rat) / 3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401)
def q11EdgeS002G037082P00LogP5 : Rat := ((15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649 : Rat) / 5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001)
def q11EdgeS002G037082P00LogP6 : Rat := ((105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921 : Rat) / 7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601)
theorem q11EdgeS002G037082P00LogH6_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 6 0 = q11EdgeS002G037082P00LogH6 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P00LogH5_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 5 1 = q11EdgeS002G037082P00LogH5 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1398141201991251323619601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH6)) = q11EdgeS002G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 5 0 q11EdgeS002G037082P00LogH6 q11EdgeS002G037082P00LogH5 q11EdgeS002G037082P00LogH6_exact hBridge32
theorem q11EdgeS002G037082P00LogH4_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 4 2 = q11EdgeS002G037082P00LogH4 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH4 = N3.frac (15441432643703123160773972) (138415978997133881038340499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15379553221903764559815611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (1 : Int) * (15379553221903764559815611 : Int) = (6875491311039844550929 : Int) * 1398141201991251323619601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH5) = N3.frac (6875491311039844550929) (15379553221903764559815611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15379553221903764559815611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138415978997133881038340499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15379553221903764559815611 + (6875491311039844550929 : Int) * 9) * (138415978997133881038340499 : Int) = (15441432643703123160773972 : Int) * 9 * 15379553221903764559815611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH5)) = N3.frac (15441432643703123160773972) (138415978997133881038340499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138415978997133881038340499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138415978997133881038340499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15441432643703123160773972 : Int) * 138415978997133881038340499 = (15441432643703123160773972 : Int) * 138415978997133881038340499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH5)) = q11EdgeS002G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 4 1 q11EdgeS002G037082P00LogH5 q11EdgeS002G037082P00LogH4 q11EdgeS002G037082P00LogH5_exact hBridge32
theorem q11EdgeS002G037082P00LogH3_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 3 3 = q11EdgeS002G037082P00LogH3 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH3 = N3.frac (27752607900235868179640333639691761993334838551545) (193525083249848562383748364108782082183466988520899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH4 = N3.frac (15441432643703123160773972) (138415978997133881038340499) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138415978997133881038340499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (15441432643703123160773972 : Int) * (193525083249848562383748364108782082183466988520899 : Int) = (106167435971787839104853052722893109982411619988 : Int) * 1398141201991251323619601 * 138415978997133881038340499 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH4) = N3.frac (106167435971787839104853052722893109982411619988) (193525083249848562383748364108782082183466988520899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193525083249848562383748364108782082183466988520899 + (106167435971787839104853052722893109982411619988 : Int) * 7) * (193525083249848562383748364108782082183466988520899 : Int) = (27752607900235868179640333639691761993334838551545 : Int) * 7 * 193525083249848562383748364108782082183466988520899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH4)) = N3.frac (27752607900235868179640333639691761993334838551545) (193525083249848562383748364108782082183466988520899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27752607900235868179640333639691761993334838551545 : Int) * 193525083249848562383748364108782082183466988520899 = (27752607900235868179640333639691761993334838551545 : Int) * 193525083249848562383748364108782082183466988520899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH4)) = q11EdgeS002G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 3 2 q11EdgeS002G037082P00LogH4 q11EdgeS002G037082P00LogH3 q11EdgeS002G037082P00LogH4_exact hBridge32
theorem q11EdgeS002G037082P00LogH2_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 2 4 = q11EdgeS002G037082P00LogH2 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH2 = N3.frac (271529456582784084287935982880294083375212377571291512709117836590635217824) (1352876962552001235021716113980329468773610313538424047304121382269572706495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH3 = N3.frac (27752607900235868179640333639691761993334838551545) (193525083249848562383748364108782082183466988520899) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (193525083249848562383748364108782082183466988520899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270575392510400247004343222796065893754722062707684809460824276453914541299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (27752607900235868179640333639691761993334838551545 : Int) * (270575392510400247004343222796065893754722062707684809460824276453914541299 : Int) = (190812814476767456718552016845637924098062972721340649658712027344135305 : Int) * 1398141201991251323619601 * 193525083249848562383748364108782082183466988520899 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH3) = N3.frac (190812814476767456718552016845637924098062972721340649658712027344135305) (270575392510400247004343222796065893754722062707684809460824276453914541299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270575392510400247004343222796065893754722062707684809460824276453914541299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1352876962552001235021716113980329468773610313538424047304121382269572706495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270575392510400247004343222796065893754722062707684809460824276453914541299 + (190812814476767456718552016845637924098062972721340649658712027344135305 : Int) * 5) * (1352876962552001235021716113980329468773610313538424047304121382269572706495 : Int) = (271529456582784084287935982880294083375212377571291512709117836590635217824 : Int) * 5 * 270575392510400247004343222796065893754722062707684809460824276453914541299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH3)) = N3.frac (271529456582784084287935982880294083375212377571291512709117836590635217824) (1352876962552001235021716113980329468773610313538424047304121382269572706495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1352876962552001235021716113980329468773610313538424047304121382269572706495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1352876962552001235021716113980329468773610313538424047304121382269572706495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271529456582784084287935982880294083375212377571291512709117836590635217824 : Int) * 1352876962552001235021716113980329468773610313538424047304121382269572706495 = (271529456582784084287935982880294083375212377571291512709117836590635217824 : Int) * 1352876962552001235021716113980329468773610313538424047304121382269572706495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH3)) = q11EdgeS002G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 2 3 q11EdgeS002G037082P00LogH3 q11EdgeS002G037082P00LogH2 q11EdgeS002G037082P00LogH3_exact hBridge32
theorem q11EdgeS002G037082P00LogH1_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 1 5 = q11EdgeS002G037082P00LogH1 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH1 = N3.frac (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661) (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH2 = N3.frac (271529456582784084287935982880294083375212377571291512709117836590635217824) (1352876962552001235021716113980329468773610313538424047304121382269572706495) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1352876962552001235021716113980329468773610313538424047304121382269572706495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (271529456582784084287935982880294083375212377571291512709117836590635217824 : Int) * (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) = (1866898419426302692972331907168728017341147804486607100473916257960474200522202191925049376558496 : Int) * 1398141201991251323619601 * 1352876962552001235021716113980329468773610313538424047304121382269572706495 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH2) = N3.frac (1866898419426302692972331907168728017341147804486607100473916257960474200522202191925049376558496) (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 + (1866898419426302692972331907168728017341147804486607100473916257960474200522202191925049376558496 : Int) * 3) * (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) = (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661 : Int) * 3 * 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH2)) = N3.frac (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661) (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661 : Int) * 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 = (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661 : Int) * 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH2)) = q11EdgeS002G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 1 4 q11EdgeS002G037082P00LogH2 q11EdgeS002G037082P00LogH1 q11EdgeS002G037082P00LogH2_exact hBridge32
theorem q11EdgeS002G037082P00LogH0_exact : hsum (q11EdgeS002G037082P00LogY ^ 2) 0 6 = q11EdgeS002G037082P00LogH0 := by
  have hBridge1 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt2 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge6 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge8 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P00LogH0 = N3.frac (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564) (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P00LogH1 = N3.frac (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661) (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495) := rfl
  have hInt19 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6875491311039844550929 : Int) * (632371239275669006529933007930036488944320557375371036136497400844662631292763335868081369843894661 : Int) * (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) = (4347862960991360736157910896236288724947050054785610850251199527301174152263422300770735758447814868671051716599925690069 : Int) * 1398141201991251323619601 * 1891513022568728111510882028068603282780938228712653287108070453760106471276723401028468961402008495 := rfl
  have hBridge23 : ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH1) = N3.frac (4347862960991360736157910896236288724947050054785610850251199527301174152263422300770735758447814868671051716599925690069) (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 + (4347862960991360736157910896236288724947050054785610850251199527301174152263422300770735758447814868671051716599925690069 : Int) * 1) * (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) = (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564 : Int) * 1 * 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH1)) = N3.frac (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564) (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564 : Int) * 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 = (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564 : Int) * 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P00LogY ^ 2) * q11EdgeS002G037082P00LogH1)) = q11EdgeS002G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 0 5 q11EdgeS002G037082P00LogH1 q11EdgeS002G037082P00LogH0 q11EdgeS002G037082P00LogH1_exact hBridge32
theorem q11EdgeS002G037082P00LogP0_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P00LogP0 := by
  have hBridge1 : q11EdgeS002G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P00LogP1_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P00LogP1 := by
  have hBridge1 : q11EdgeS002G037082P00LogP1 = N3.frac (6875491311039844550929) (1398141201991251323619601) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6875491311039844550929 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP0 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6875491311039844550929 : Int) * 1398141201991251323619601 = (6875491311039844550929 : Int) * 1398141201991251323619601 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP0 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 0 q11EdgeS002G037082P00LogP0 q11EdgeS002G037082P00LogP1 q11EdgeS002G037082P00LogP0_exact hBridge19
theorem q11EdgeS002G037082P00LogP2_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P00LogP2 := by
  have hBridge1 : q11EdgeS002G037082P00LogP2 = N3.frac (47272380768184400448407660544076733674763041) (1954798820705541034179276405139212951348151399201) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP1 = N3.frac (6875491311039844550929) (1398141201991251323619601) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1954798820705541034179276405139212951348151399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6875491311039844550929 : Int) * (6875491311039844550929 : Int) * (1954798820705541034179276405139212951348151399201 : Int) = (47272380768184400448407660544076733674763041 : Int) * 1398141201991251323619601 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP1 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (47272380768184400448407660544076733674763041) (1954798820705541034179276405139212951348151399201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1954798820705541034179276405139212951348151399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1954798820705541034179276405139212951348151399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47272380768184400448407660544076733674763041 : Int) * 1954798820705541034179276405139212951348151399201 = (47272380768184400448407660544076733674763041 : Int) * 1954798820705541034179276405139212951348151399201 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP1 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 1 q11EdgeS002G037082P00LogP1 q11EdgeS002G037082P00LogP2 q11EdgeS002G037082P00LogP1_exact hBridge19
theorem q11EdgeS002G037082P00LogP3_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P00LogP3 := by
  have hBridge1 : q11EdgeS002G037082P00LogP3 = N3.frac (325020843223818897311824377343167024365596597643624816309131415089) (2733084772832325727316598210061271654088101643511967772331558348019338801) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP2 = N3.frac (47272380768184400448407660544076733674763041) (1954798820705541034179276405139212951348151399201) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (1954798820705541034179276405139212951348151399201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2733084772832325727316598210061271654088101643511967772331558348019338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47272380768184400448407660544076733674763041 : Int) * (6875491311039844550929 : Int) * (2733084772832325727316598210061271654088101643511967772331558348019338801 : Int) = (325020843223818897311824377343167024365596597643624816309131415089 : Int) * 1954798820705541034179276405139212951348151399201 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP2 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (325020843223818897311824377343167024365596597643624816309131415089) (2733084772832325727316598210061271654088101643511967772331558348019338801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2733084772832325727316598210061271654088101643511967772331558348019338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2733084772832325727316598210061271654088101643511967772331558348019338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325020843223818897311824377343167024365596597643624816309131415089 : Int) * 2733084772832325727316598210061271654088101643511967772331558348019338801 = (325020843223818897311824377343167024365596597643624816309131415089 : Int) * 2733084772832325727316598210061271654088101643511967772331558348019338801 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP2 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 2 q11EdgeS002G037082P00LogP2 q11EdgeS002G037082P00LogP3 q11EdgeS002G037082P00LogP2_exact hBridge19
theorem q11EdgeS002G037082P00LogP4_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P00LogP4 := by
  have hBridge1 : q11EdgeS002G037082P00LogP4 = N3.frac (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681) (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP3 = N3.frac (325020843223818897311824377343167024365596597643624816309131415089) (2733084772832325727316598210061271654088101643511967772331558348019338801) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (2733084772832325727316598210061271654088101643511967772331558348019338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325020843223818897311824377343167024365596597643624816309131415089 : Int) * (6875491311039844550929 : Int) * (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 : Int) = (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681 : Int) * 2733084772832325727316598210061271654088101643511967772331558348019338801 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP3 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681) (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681 : Int) * 3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 = (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681 : Int) * 3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP3 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 3 q11EdgeS002G037082P00LogP3 q11EdgeS002G037082P00LogP4 q11EdgeS002G037082P00LogP3_exact hBridge19
theorem q11EdgeS002G037082P00LogP5_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P00LogP5 := by
  have hBridge1 : q11EdgeS002G037082P00LogP5 = N3.frac (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649) (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP4 = N3.frac (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681) (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234677983492210366245867740580743748844338226642393896627684664787151248155267499567681 : Int) * (6875491311039844550929 : Int) * (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 : Int) = (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649 : Int) * 3821238429431773962648246521350713702587753997399299569915293845980013073286309901067614063438401 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP4 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649) (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649 : Int) * 5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 = (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649 : Int) * 5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP4 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 4 q11EdgeS002G037082P00LogP4 q11EdgeS002G037082P00LogP5 q11EdgeS002G037082P00LogP4_exact hBridge19
theorem q11EdgeS002G037082P00LogP6_exact : (q11EdgeS002G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P00LogP6 := by
  have hBridge1 : q11EdgeS002G037082P00LogP6 = N3.frac (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921) (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601) := rfl
  have hBridge2 : q11EdgeS002G037082P00LogP5 = N3.frac (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649) (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001) := rfl
  have hBridge3 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hInt4 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge8 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge10 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge9.trans hBridge8
  have hInt11 : (5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15364509058472733550030761737230770958822181373162454559867832523076666614111810413010235445105933951086925649 : Int) * (6875491311039844550929 : Int) * (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 : Int) = (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921 : Int) * 5342630890820901846737879762731742525293058079376170811597821628580873935860754514652277836302798617507716661575019698001 * 1398141201991251323619601 := rfl
  have hBridge15 : (q11EdgeS002G037082P00LogP5 * (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921) (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921 : Int) * 7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 = (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921 : Int) * 7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 := rfl
  have hBridge19 : (q11EdgeS002G037082P00LogP5 * (q11EdgeS002G037082P00LogY ^ 2)) = q11EdgeS002G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00LogY ^ 2) 5 q11EdgeS002G037082P00LogP5 q11EdgeS002G037082P00LogP6 q11EdgeS002G037082P00LogP5_exact hBridge19
def q11EdgeS002G037082P00LogPositive : QI := ⟨((1678708035617 : Rat) / 1099511627776), ((1678708035619 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P00LogPositive_exact : logPos q11EdgeS002G037082P00LogArgument q11EdgeS002G037082P00LogK = q11EdgeS002G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P00LogArgument q11EdgeS002G037082P00LogK q11EdgeS002G037082P00LogDown q11EdgeS002G037082P00LogUp q11EdgeS002G037082P00LogY q11EdgeS002G037082P00LogH0 q11EdgeS002G037082P00LogP6 q11EdgeS002G037082P00LogPositive
    q11EdgeS002G037082P00LogDown_exact q11EdgeS002G037082P00LogUp_exact q11EdgeS002G037082P00LogY_exact q11EdgeS002G037082P00LogH0_exact q11EdgeS002G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00LogDown = N3.frac (632674396311) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082P00LogUp = N3.frac (1265348792623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P00LogY = N3.frac (82918582423) (1182430210199) := rfl
  have hBridge7 : q11EdgeS002G037082P00LogH0 = N3.frac (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564) (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495) := rfl
  have hBridge8 : q11EdgeS002G037082P00LogP6 = N3.frac (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921) (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (632674396311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632674396310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1182430210199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1182430210198 rfl
  have hInt15 : (0 : Int) * 1182430210199 ≤ (82918582423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82918582423 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82918582423 : Int) * (2648950153917337774871408393448448838745010799345990162591172905674833772403336907053648264728333130534990799196234676200564 : Int) * (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) = (219647191672013308614406295098249218236976813845595599791363341831443108593850114127765823721727214387667252668699627149787182513086572 : Int) * 1182430210199 * 2644602290956346414135250482552212550020063749291204551740921706147532598251073484752877528969885315666319747479634750510495 := rfl
  have hBridge21 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0) = N3.frac (219647191672013308614406295098249218236976813845595599791363341831443108593850114127765823721727214387667252668699627149787182513086572) (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (219647191672013308614406295098249218236976813845595599791363341831443108593850114127765823721727214387667252668699627149787182513086572 : Int) * (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) = (439294383344026617228812590196498436473953627691191199582726683662886217187700228255531647443454428775334505337399254299574365026173144 : Int) * 1 * 3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) = N3.frac (439294383344026617228812590196498436473953627691191199582726683662886217187700228255531647443454428775334505337399254299574365026173144) (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8832460871482667354940047805196770270893171893476580721144503335309846404931080856242924010672479087266253249439172012956699243313456077888600273574725612599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82918582423 : Int) * (105638548529922262417334084777933478584768802794139229485381458395318130424644113287808727176991645205628860674516729042927616877921 : Int) * (8832460871482667354940047805196770270893171893476580721144503335309846404931080856242924010672479087266253249439172012956699243313456077888600273574725612599 : Int) = (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 1182430210199 * 7469752375487925526038404097874941689299412011222207973620095471477718254599580066190635959394628906975171157840354021863555729824095485224117601 := rfl
  have hBridge31 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) = N3.frac (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583) (8832460871482667354940047805196770270893171893476580721144503335309846404931080856242924010672479087266253249439172012956699243313456077888600273574725612599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1182430210199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (82918582423 : Int) * (82918582423 : Int) * (1398141201991251323619601 : Int) = (6875491311039844550929 : Int) * 1182430210199 * 1182430210199 := rfl
  have hBridge36 : (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) = N3.frac (6875491311039844550929) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082P00LogY ^ 2) = (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogY) := pow_two q11EdgeS002G037082P00LogY
  have hBridge38 : (q11EdgeS002G037082P00LogY ^ 2) = N3.frac (6875491311039844550929) (1398141201991251323619601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1398141201991251323619601 - (6875491311039844550929 : Int) * 1) * (1398141201991251323619601 : Int) = (1391265710680211479068672 : Int) * 1 * 1398141201991251323619601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2)) = N3.frac (1391265710680211479068672) (1398141201991251323619601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8832460871482667354940047805196770270893171893476580721144503335309846404931080856242924010672479087266253249439172012956699243313456077888600273574725612599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1398141201991251323619601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8789026411579411827708638139937928289791735154020986458226096063819791030799870511668663031840964514352886282397453614226238963561229712814448701668985929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1391265710680211479068672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 1398141201991251323619601 * (8789026411579411827708638139937928289791735154020986458226096063819791030799870511668663031840964514352886282397453614226238963561229712814448701668985929728 : Int) = (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 8832460871482667354940047805196770270893171893476580721144503335309846404931080856242924010672479087266253249439172012956699243313456077888600273574725612599 * (1391265710680211479068672 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))) = N3.frac (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583) (8789026411579411827708638139937928289791735154020986458226096063819791030799870511668663031840964514352886282397453614226238963561229712814448701668985929728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8789026411579411827708638139937928289791735154020986458226096063819791030799870511668663031840964514352886282397453614226238963561229712814448701668985929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * (4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 : Int) = (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 1 * 8789026411579411827708638139937928289791735154020986458226096063819791030799870511668663031840964514352886282397453614226238963561229712814448701668985929728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2)))) = N3.frac (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583) (4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G037082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G037082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1265348792623 : Int) * 549755813888 - (632674396311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265348792622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (632674396311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1265348792622 : Int) = (1 : Int) * 1099511627776 * (632674396311 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) / q11EdgeS002G037082P00LogDown) = N3.frac (1) (1265348792622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((439294383344026617228812590196498436473953627691191199582726683662886217187700228255531647443454428775334505337399254299574365026173144 : Int) * 4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 - (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505) * (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) = (101862535406823962719006054095016145329420975023773763649533431987535594818085617783859173531534119444675322825753194093056779993882217883050242845935604897933 : Int) * 3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 * 4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) = N3.frac (101862535406823962719006054095016145329420975023773763649533431987535594818085617783859173531534119444675322825753194093056779993882217883050242845935604897933) (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((101862535406823962719006054095016145329420975023773763649533431987535594818085617783859173531534119444675322825753194093056779993882217883050242845935604897933 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) * (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Int) = (105577201854762632315564705325491970157847317294333247462367252636001783857828746530675613550891185199407197286093180923081481932176029124843444923610669040908878033899032829 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogK : Rat) * L2.lo)) = N3.frac (105577201854762632315564705325491970157847317294333247462367252636001783857828746530675613550891185199407197286093180923081481932176029124843444923610669040908878033899032829) (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((439294383344026617228812590196498436473953627691191199582726683662886217187700228255531647443454428775334505337399254299574365026173144 : Int) * 4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 + (8759398693324444598034351532586346795642257366884866401421314331548131714922116898096917465484101842165309467387498772838351505314858367382583 : Int) * 3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505) * (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) = (101862535406826853320574851161733496665426728518216325594464503993448063851815028667325097830110491427438932579361108645181017868477254539046996749196841150323 : Int) * 3127057642788269647199004132899728867512749780741779035376923624390028680655221440353740398149965205744249926757089118517869525405538505 * 4394513205789705913854319069968964144895867577010493229113048031909895515399935255834331515920482257176443141198726807113119481780614856407224350834492964864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) = N3.frac (101862535406826853320574851161733496665426728518216325594464503993448063851815028667325097830110491427438932579361108645181017868477254539046996749196841150323) (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265348792622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((101862535406826853320574851161733496665426728518216325594464503993448063851815028667325097830110491427438932579361108645181017868477254539046996749196841150323 : Int) * 1265348792622 + (1 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) * (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) = (101862535407399892693736769812918528377621850571900992353774034087434295915808413675620189198130004160508932343082045808934493840752101156784034787223240402803 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 * 1265348792622 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) / q11EdgeS002G037082P00LogDown)) = N3.frac (101862535407399892693736769812918528377621850571900992353774034087434295915808413675620189198130004160508932343082045808934493840752101156784034787223240402803) (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((101862535407399892693736769812918528377621850571900992353774034087434295915808413675620189198130004160508932343082045808934493840752101156784034787223240402803 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560) * (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Int) = (105577201854817557278197924574818007183277310050339200952820613994674132248725553413752403520018636461905951684208587995219881064281423785800888291594986668575769516803026691 : Int) * 725094678955301475785962646544879083907818150206731382803652925265132760040989317212664700126879572434113118297789923173664714493801451307192017887691339202560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) / q11EdgeS002G037082P00LogDown)) + ((q11EdgeS002G037082P00LogK : Rat) * L2.hi)) = N3.frac (105577201854817557278197924574818007183277310050339200952820613994674132248725553413752403520018636461905951684208587995219881064281423785800888291594986668575769516803026691) (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1678708035617 : Int) * 69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 ≤ (105577201854762632315564705325491970157847317294333247462367252636001783857828746530675613550891185199407197286093180923081481932176029124843444923610669040908878033899032829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32795215508187045301518455167724586219517997383731698871335796856204013228277979679103212992223786447674773544559707354012602643937819216426192103609669542176093845852258304 rfl
  have hInt114 : (105577201854762632315564705325491970157847317294333247462367252636001783857828746530675613550891185199407197286093180923081481932176029124843444923610669040908878033899032829 : Int) * 1099511627776 < ((1678708035617 : Int)+1) * 69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36355201720063598980437516220603878661217223545102394489913452150556847218746300603171481462625415940527237401503327006268837565813448341403857209715386457823906154147741695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogK : Rat) * L2.lo))) = N3.frac (1678708035617) 1099511627776 := root129_rdn_cert (1678708035617 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1678708035619 : Int)-1) * 69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 < (105577201854817557278197924574818007183277310050339200952820613994674132248725553413752403520018636461905951684208587995219881064281423785800888291594986668575769516803026691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24035433350323273097130244549172562826777099090221829194659301364965629233735945557021242573486297503783139190250159889719308094404743854368981626919161011896860584984969215 rfl
  have hInt118 : (105577201854817557278197924574818007183277310050339200952820613994674132248725553413752403520018636461905951684208587995219881064281423785800888291594986668575769516803026691 : Int) * 1099511627776 ≤ (1678708035619 : Int) * 69150417228250644281955971388328464880735220928834093361249249006760860447024280282274694454849202388202010946063034360281440209751267557830049313325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45114983877927371184825726839155902053958121838612264166589947641795231213288334725253451881362904884418871755812874470562132115346523703461067686405894988103139415015030784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) / q11EdgeS002G037082P00LogDown)) + ((q11EdgeS002G037082P00LogK : Rat) * L2.hi))) = N3.frac (1678708035619) 1099511627776 := root129_rup_cert (1678708035619 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082P00LogPositive.lo = N3.frac (1678708035617) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G037082P00LogPositive.hi = N3.frac (1678708035619) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1678708035617 : Int) * 1099511627776 = (1678708035617 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogK : Rat) * L2.lo))) = q11EdgeS002G037082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1678708035619 : Int) * 1099511627776 = (1678708035619 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P00LogY * q11EdgeS002G037082P00LogP6) / ((1 : Rat) - (q11EdgeS002G037082P00LogY ^ 2))))) + ((q11EdgeS002G037082P00LogUp - q11EdgeS002G037082P00LogDown) / q11EdgeS002G037082P00LogDown)) + ((q11EdgeS002G037082P00LogK : Rat) * L2.hi))) = q11EdgeS002G037082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082P00LogValue : QI := ⟨((1678708035617 : Rat) / 1099511627776), ((1678708035619 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P00LogValue_exact : logI q11EdgeS002G037082P00LogArgument = q11EdgeS002G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P00LogArgument q11EdgeS002G037082P00LogK q11EdgeS002G037082P00LogPositive q11EdgeS002G037082P00LogValue q11EdgeS002G037082P00LogK_exact q11EdgeS002G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00LogArgument = N3.frac (116970018306853759161376182955607134898553601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (116970018306853759161376182955607134898553601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116970018306853759161376182955607134898553600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P00LogPositive.lo = N3.frac (1678708035617) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P00LogPositive.hi = N3.frac (1678708035619) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082P00LogValue.lo = N3.frac (1678708035617) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P00LogValue.hi = N3.frac (1678708035619) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1678708035617 : Int) * 1099511627776 = (1678708035617 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P00LogPositive.lo = q11EdgeS002G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1678708035619 : Int) * 1099511627776 = (1678708035619 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082P00LogPositive.hi = q11EdgeS002G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P00AtanMagnitude : Rat := ((10765659751465643843199 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082P00AtanReduced : Rat := ((1034692428950000000000 : Rat) / 10765659751465643843199)
def q11EdgeS002G037082P00AtanRatio : Rat := ((1034692428950000000000 : Rat) / 10765659751465643843199)
def q11EdgeS002G037082P00AtanDown : Rat := ((105674559949 : Rat) / 1099511627776)
def q11EdgeS002G037082P00AtanUp : Rat := ((52837279975 : Rat) / 549755813888)
def q11EdgeS002G037082P00AtanIndex : Nat := 0
theorem q11EdgeS002G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P00AtanArgument = q11EdgeS002G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P00AtanArgument = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (10765659751465643843199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10765659751465643843199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P00AtanMagnitude = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10765659751465643843199 : Int) * 1034692428950000000000 = (10765659751465643843199 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P00AtanArgument = q11EdgeS002G037082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P00AtanMagnitude = q11EdgeS002G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P00AtanMagnitude = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (10765659751465643843199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9730967322515643843198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (10765659751465643843199 : Int) = (1034692428950000000000 : Int) * 1 * (10765659751465643843199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P00AtanMagnitude) = N3.frac (1034692428950000000000) (10765659751465643843199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P00AtanReduced = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hInt14 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 10765659751465643843199 = (1034692428950000000000 : Int) * 10765659751465643843199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P00AtanMagnitude) = q11EdgeS002G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P00AtanIndex_exact : atIdx q11EdgeS002G037082P00AtanReduced = q11EdgeS002G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P00AtanReduced = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10765659751465643843199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10765659751465643843198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 10765659751465643843199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2488120319865643843198 rfl
  have hBridge13 : q11EdgeS002G037082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082P00AtanIndex]
theorem q11EdgeS002G037082P00AtanRatio_exact : (q11EdgeS002G037082P00AtanReduced - (q11EdgeS002G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P00AtanReduced * ((q11EdgeS002G037082P00AtanIndex : Rat) / 4)) = q11EdgeS002G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P00AtanReduced = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 10765659751465643843199) * (10765659751465643843199 : Int) = (1034692428950000000000 : Int) * 10765659751465643843199 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082P00AtanReduced - ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (10765659751465643843199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10765659751465643843199 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082P00AtanReduced * ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P00AtanReduced * ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (10765659751465643843199 : Int) = (1034692428950000000000 : Int) * 10765659751465643843199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P00AtanReduced - ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P00AtanReduced * ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (10765659751465643843199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P00AtanRatio = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hInt35 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10765659751465643843199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 10765659751465643843199 = (1034692428950000000000 : Int) * 10765659751465643843199 := rfl
  have hBridge38 : ((q11EdgeS002G037082P00AtanReduced - ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P00AtanReduced * ((q11EdgeS002G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P00AtanDown_exact : rdn q11EdgeS002G037082P00AtanRatio = q11EdgeS002G037082P00AtanDown := by
  have hBridge1 : q11EdgeS002G037082P00AtanRatio = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hInt2 : 0 < (10765659751465643843199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105674559949 : Int) * 10765659751465643843199 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5525105593184518563149 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((105674559949 : Int)+1) * 10765659751465643843199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5240554158281125280049 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P00AtanRatio) = N3.frac (105674559949) 1099511627776 := root129_rdn_cert (105674559949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105674559949 : Int) * 1099511627776 = (105674559949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P00AtanRatio) = q11EdgeS002G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P00AtanUp_exact : rup q11EdgeS002G037082P00AtanRatio = q11EdgeS002G037082P00AtanUp := by
  have hBridge1 : q11EdgeS002G037082P00AtanRatio = N3.frac (1034692428950000000000) (10765659751465643843199) := rfl
  have hInt2 : 0 < (10765659751465643843199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105674559950 : Int)-1) * 10765659751465643843199 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5525105593184518563148 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (105674559950 : Int) * 10765659751465643843199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5240554158281125280050 rfl
  have hBridge5 : (rup q11EdgeS002G037082P00AtanRatio) = N3.frac (105674559950) 1099511627776 := root129_rup_cert (105674559950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P00AtanUp = N3.frac (52837279975) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105674559950 : Int) * 549755813888 = (52837279975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P00AtanRatio) = q11EdgeS002G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P00AtanH0 : Rat := ((1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G037082P00AtanH1 : Rat := ((350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G037082P00AtanH2 : Rat := ((173771978039657967178056624979586420877892483782897231137894607171087170299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G037082P00AtanH3 : Rat := ((143657002243371827084287757536889518010482388271535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082P00AtanH4 : Rat := ((13197680002177187767824527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P00AtanP1 : Rat := ((11167112620414794882601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P00AtanP2 : Rat := ((124704404277027386736582145843871977372525201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P00AtanP3 : Rat := ((1392588126823301255243624313682445723878382150284646939191708927801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P00AtanP4 : Rat := ((15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P00AtanP5 : Rat := ((173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P00AtanP6 : Rat := ((1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P00AtanH6_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 6 0 = q11EdgeS002G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P00AtanH5_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 5 1 = q11EdgeS002G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11167112620414794882601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH6)) = q11EdgeS002G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 5 0 q11EdgeS002G037082P00AtanH6 q11EdgeS002G037082P00AtanH5 q11EdgeS002G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15bde19c3bb3e2b9 : q11EdgeS002G037082P00AtanH4 = N3.frac (13197680002177187767824527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanH4_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 4 2 = q11EdgeS002G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH4 = N3.frac (13197680002177187767824527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15bde19c3bb3e2b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11167112620414794882601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11167112620414794882601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH5) = N3.frac (-11167112620414794882601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11167112620414794882601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13197680002177187767824527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH5)) = N3.frac (13197680002177187767824527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13197680002177187767824527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13197680002177187767824527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH5)) = q11EdgeS002G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 4 1 q11EdgeS002G037082P00AtanH5 q11EdgeS002G037082P00AtanH4 q11EdgeS002G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5af2d7c9773620c6 : q11EdgeS002G037082P00AtanH3 = N3.frac (143657002243371827084287757536889518010482388271535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanH3_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 3 3 = q11EdgeS002G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH3 = N3.frac (143657002243371827084287757536889518010482388271535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5af2d7c9773620c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH4 = N3.frac (13197680002177187767824527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15bde19c3bb3e2b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11167112620414794882601 : Int) * (13197680002177187767824527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-147379978912508831125291557431785847922133354727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH4) = N3.frac (-147379978912508831125291557431785847922133354727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-147379978912508831125291557431785847922133354727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143657002243371827084287757536889518010482388271535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH4)) = N3.frac (143657002243371827084287757536889518010482388271535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143657002243371827084287757536889518010482388271535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143657002243371827084287757536889518010482388271535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH4)) = q11EdgeS002G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 3 2 q11EdgeS002G037082P00AtanH4 q11EdgeS002G037082P00AtanH3 q11EdgeS002G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e784adf1038b8edb : q11EdgeS002G037082P00AtanH2 = N3.frac (173771978039657967178056624979586420877892483782897231137894607171087170299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanH2_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 2 4 = q11EdgeS002G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH2 = N3.frac (173771978039657967178056624979586420877892483782897231137894607171087170299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e784adf1038b8edb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH3 = N3.frac (143657002243371827084287757536889518010482388271535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5af2d7c9773620c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11167112620414794882601 : Int) * (143657002243371827084287757536889518010482388271535 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-229176274680416290137965518792502437805684401557809143228881351376437505 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH3) = N3.frac (-229176274680416290137965518792502437805684401557809143228881351376437505) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-229176274680416290137965518792502437805684401557809143228881351376437505 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173771978039657967178056624979586420877892483782897231137894607171087170299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH3)) = N3.frac (173771978039657967178056624979586420877892483782897231137894607171087170299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173771978039657967178056624979586420877892483782897231137894607171087170299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173771978039657967178056624979586420877892483782897231137894607171087170299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH3)) = q11EdgeS002G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 2 3 q11EdgeS002G037082P00AtanH3 q11EdgeS002G037082P00AtanH2 q11EdgeS002G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1bd44b8226b5224 : q11EdgeS002G037082P00AtanH1 = N3.frac (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanH1_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 1 5 = q11EdgeS002G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH1 = N3.frac (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1bd44b8226b5224
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH2 = N3.frac (173771978039657967178056624979586420877892483782897231137894607171087170299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e784adf1038b8edb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11167112620414794882601 : Int) * (173771978039657967178056624979586420877892483782897231137894607171087170299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1940531249041107072987925400501963071987882468124716198170066981331680993789894188905710999067699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH2) = N3.frac (-1940531249041107072987925400501963071987882468124716198170066981331680993789894188905710999067699) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1940531249041107072987925400501963071987882468124716198170066981331680993789894188905710999067699 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH2)) = N3.frac (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH2)) = q11EdgeS002G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 1 4 q11EdgeS002G037082P00AtanH2 q11EdgeS002G037082P00AtanH1 q11EdgeS002G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9be964db5d01a716 : q11EdgeS002G037082P00AtanH0 = N3.frac (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanH0_exact : hsum (-q11EdgeS002G037082P00AtanDown ^ 2) 0 6 = q11EdgeS002G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge8 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (-11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P00AtanH0 = N3.frac (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9be964db5d01a716
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P00AtanH1 = N3.frac (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1bd44b8226b5224
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11167112620414794882601 : Int) * (350497329677909056522190656117474135837458363720722990843091798309334573760015796564883033345467341 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3914043153667863259016960866218802371389662408869588335365797711256266642929379658024274097980085320374773313985574633941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH1) = N3.frac (-3914043153667863259016960866218802371389662408869588335365797711256266642929379658024274097980085320374773313985574633941) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3914043153667863259016960866218802371389662408869588335365797711256266642929379658024274097980085320374773313985574633941 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH1)) = N3.frac (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P00AtanDown ^ 2)) * q11EdgeS002G037082P00AtanH1)) = q11EdgeS002G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P00AtanDown ^ 2) 0 5 q11EdgeS002G037082P00AtanH1 q11EdgeS002G037082P00AtanH0 q11EdgeS002G037082P00AtanH1_exact hBridge33
theorem q11EdgeS002G037082P00AtanP0_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_627751ff973fc021 : q11EdgeS002G037082P00AtanP1 = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP1_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP1 = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_627751ff973fc021
  have hBridge2 : q11EdgeS002G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP0 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11167112620414794882601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11167112620414794882601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP0 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 0 q11EdgeS002G037082P00AtanP0 q11EdgeS002G037082P00AtanP1 q11EdgeS002G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf8511eb7a380bd9 : q11EdgeS002G037082P00AtanP2 = N3.frac (124704404277027386736582145843871977372525201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP2_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP2 = N3.frac (124704404277027386736582145843871977372525201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf8511eb7a380bd9
  have hBridge2 : q11EdgeS002G037082P00AtanP1 = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_627751ff973fc021
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11167112620414794882601 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (124704404277027386736582145843871977372525201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP1 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (124704404277027386736582145843871977372525201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124704404277027386736582145843871977372525201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (124704404277027386736582145843871977372525201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP1 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 1 q11EdgeS002G037082P00AtanP1 q11EdgeS002G037082P00AtanP2 q11EdgeS002G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b32f24f1b2bc02bb : q11EdgeS002G037082P00AtanP3 = N3.frac (1392588126823301255243624313682445723878382150284646939191708927801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP3_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP3 = N3.frac (1392588126823301255243624313682445723878382150284646939191708927801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b32f24f1b2bc02bb
  have hBridge2 : q11EdgeS002G037082P00AtanP2 = N3.frac (124704404277027386736582145843871977372525201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf8511eb7a380bd9
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124704404277027386736582145843871977372525201 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1392588126823301255243624313682445723878382150284646939191708927801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP2 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (1392588126823301255243624313682445723878382150284646939191708927801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1392588126823301255243624313682445723878382150284646939191708927801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1392588126823301255243624313682445723878382150284646939191708927801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP2 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 2 q11EdgeS002G037082P00AtanP2 q11EdgeS002G037082P00AtanP3 q11EdgeS002G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_00939e248bc8259a : q11EdgeS002G037082P00AtanP4 = N3.frac (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP4_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP4 = N3.frac (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00939e248bc8259a
  have hBridge2 : q11EdgeS002G037082P00AtanP3 = N3.frac (1392588126823301255243624313682445723878382150284646939191708927801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b32f24f1b2bc02bb
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1392588126823301255243624313682445723878382150284646939191708927801 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP3 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP3 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 3 q11EdgeS002G037082P00AtanP3 q11EdgeS002G037082P00AtanP4 q11EdgeS002G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc56aa3403cb41ac : q11EdgeS002G037082P00AtanP5 = N3.frac (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP5_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP5 = N3.frac (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc56aa3403cb41ac
  have hBridge2 : q11EdgeS002G037082P00AtanP4 = N3.frac (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00939e248bc8259a
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15551188446088286386070135991102113398434975927657105413321239432887974839159779380090401 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP4 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP4 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 4 q11EdgeS002G037082P00AtanP4 q11EdgeS002G037082P00AtanP5 q11EdgeS002G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a05f7fbe6b7b4da : q11EdgeS002G037082P00AtanP6 = N3.frac (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanP6_exact : (q11EdgeS002G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P00AtanP6 = N3.frac (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a05f7fbe6b7b4da
  have hBridge2 : q11EdgeS002G037082P00AtanP5 = N3.frac (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc56aa3403cb41ac
  have hBridge3 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105674559949 : Int) * (105674559949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11167112620414794882601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P00AtanDown ^ 2) = (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanDown) := pow_two q11EdgeS002G037082P00AtanDown
  have hBridge10 : (q11EdgeS002G037082P00AtanDown ^ 2) = N3.frac (11167112620414794882601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173661872758761245921859226200543846860515613838842693870814719093947011964688221853617216293406278439562013001 : Int) * (11167112620414794882601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P00AtanP5 * (q11EdgeS002G037082P00AtanDown ^ 2)) = N3.frac (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P00AtanP5 * (q11EdgeS002G037082P00AtanDown ^ 2)) = q11EdgeS002G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P00AtanDown ^ 2) 5 q11EdgeS002G037082P00AtanP5 q11EdgeS002G037082P00AtanP6 q11EdgeS002G037082P00AtanP5_exact hBridge19
def q11EdgeS002G037082P00AtanSeries : QI := ⟨((2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Rat) / (6435 * 2 ^ 520)), ((2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G037082P00AtanShifted : QI := ⟨((2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Rat) / (6435 * 2 ^ 520)), ((2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G037082P00AtanPositive : QI := ⟨((621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Rat) / (122737884521484375 * 2 ^ 520)), ((621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G037082P00AtanValue : QI := ⟨((810878927183 : Rat) / 549755813888), ((50679932949 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_b42f68d7b02ddcb9 : q11EdgeS002G037082P00AtanSeries.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d17a39bffb56ddf9 : q11EdgeS002G037082P00AtanSeries.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanSeries_exact : atser q11EdgeS002G037082P00AtanRatio = q11EdgeS002G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P00AtanRatio q11EdgeS002G037082P00AtanDown q11EdgeS002G037082P00AtanUp q11EdgeS002G037082P00AtanH0 q11EdgeS002G037082P00AtanP6 q11EdgeS002G037082P00AtanSeries
    q11EdgeS002G037082P00AtanDown_exact q11EdgeS002G037082P00AtanUp_exact q11EdgeS002G037082P00AtanH0_exact q11EdgeS002G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00AtanDown = N3.frac (105674559949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P00AtanUp = N3.frac (52837279975) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082P00AtanH0 = N3.frac (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9be964db5d01a716
  have hBridge7 : q11EdgeS002G037082P00AtanP6 = N3.frac (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a05f7fbe6b7b4da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105674559949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105674559949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (105674559949 : Int) * (1274299646499351888620663029275272075421814705041596050515810583776364306255407011683650175775688141240397296812524434587179 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (134661054386985269143690626207277680957448207510287894378874657907604096690650803961558833923152344058236743362592659976810176302293871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) = N3.frac (134661054386985269143690626207277680957448207510287894378874657907604096690650803961558833923152344058236743362592659976810176302293871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105674559949 : Int) * (1939301690969230981024157869763873930890914579247647389384181905413621816588957380544496202060705470589282744291805615276609030695601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) = N3.frac (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat)) = N3.frac (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((134661054386985269143690626207277680957448207510287894378874657907604096690650803961558833923152344058236743362592659976810176302293871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) - ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat))) = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((134661054386985269143690626207277680957448207510287894378874657907604096690650803961558833923152344058236743362592659976810176302293871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (204934852801525071218665452225602630184410235684143625366692076955952826298344059401755370166666837589019415718575650041002851231677069045084349 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2116337932084533630876438883391175246315377964034690729606893973859329424353929004315249012630715094543414788255823988578785713616790537791322288028913315167603 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) + ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat))) = N3.frac (2116337932084533630876438883391175246315377964034690729606893973859329424353929004315249012630715094543414788255823988578785713616790537791322288028913315167603) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52837279975 : Int) * 1099511627776 - (105674559949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082P00AtanUp - q11EdgeS002G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2116337932084533630876438883391175246315377964034690729606893973859329424353929004315249012630715094543414788255823988578785713616790537791322288028913315167603 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) + ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P00AtanUp - q11EdgeS002G037082P00AtanDown)) = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082P00AtanSeries.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42f68d7b02ddcb9
  have hBridge52 : q11EdgeS002G037082P00AtanSeries.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d17a39bffb56ddf9
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) - ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat))) = q11EdgeS002G037082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanH0) + ((q11EdgeS002G037082P00AtanDown * q11EdgeS002G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P00AtanUp - q11EdgeS002G037082P00AtanDown)) = q11EdgeS002G037082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e95be6660a4f5ee : q11EdgeS002G037082P00AtanShifted.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03d7e8809afb5ef8 : q11EdgeS002G037082P00AtanShifted.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanShifted_exact : atanS q11EdgeS002G037082P00AtanReduced = q11EdgeS002G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P00AtanReduced q11EdgeS002G037082P00AtanRatio q11EdgeS002G037082P00AtanIndex q11EdgeS002G037082P00AtanSeries q11EdgeS002G037082P00AtanShifted
    q11EdgeS002G037082P00AtanIndex_exact q11EdgeS002G037082P00AtanRatio_exact q11EdgeS002G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00AtanSeries.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b42f68d7b02ddcb9
  have hBridge5 : q11EdgeS002G037082P00AtanSeries.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d17a39bffb56ddf9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082P00AtanSeries.lo) = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082P00AtanSeries.hi) = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082P00AtanShifted.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e95be6660a4f5ee
  have hBridge17 : q11EdgeS002G037082P00AtanShifted.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03d7e8809afb5ef8
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082P00AtanSeries.lo) = q11EdgeS002G037082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082P00AtanSeries.hi) = q11EdgeS002G037082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fe0540f10ef63195 : q11EdgeS002G037082P00AtanPositive.lo = N3.frac (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24b9f05d2df53250 : q11EdgeS002G037082P00AtanPositive.hi = N3.frac (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P00AtanPositive_exact : atanP q11EdgeS002G037082P00AtanMagnitude = q11EdgeS002G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P00AtanMagnitude q11EdgeS002G037082P00AtanReduced q11EdgeS002G037082P00AtanShifted q11EdgeS002G037082P00AtanPositive
    q11EdgeS002G037082P00AtanReduced_exact q11EdgeS002G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00AtanMagnitude = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (10765659751465643843199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9730967322515643843198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P00AtanShifted.lo = N3.frac (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e95be6660a4f5ee
  have hBridge24 : q11EdgeS002G037082P00AtanShifted.hi = N3.frac (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03d7e8809afb5ef8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2116337932104622082797722293400115824489096989212182958654943063215108099389118271454554204396189264316628359090237474880551965235122745514818508144859292450163 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P00AtanShifted.hi) = N3.frac (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2116337932084330745372165373570668767517674617430808163473566671670216399197742611017213652011907356726949788086610859357224323723249944968602927730558681662093 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P00AtanShifted.lo) = N3.frac (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P00AtanPositive.lo = N3.frac (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe0540f10ef63195
  have hBridge46 : q11EdgeS002G037082P00AtanPositive.hi = N3.frac (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24b9f05d2df53250
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P00AtanShifted.hi) = q11EdgeS002G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P00AtanShifted.lo) = q11EdgeS002G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P00AtanValue_exact : atanI q11EdgeS002G037082P00AtanArgument = q11EdgeS002G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P00AtanArgument q11EdgeS002G037082P00AtanMagnitude q11EdgeS002G037082P00AtanPositive q11EdgeS002G037082P00AtanValue
    q11EdgeS002G037082P00AtanMagnitude_exact q11EdgeS002G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00AtanArgument = N3.frac (10765659751465643843199) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (10765659751465643843199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10765659751465643843199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P00AtanPositive.lo = N3.frac (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe0540f10ef63195
  have hBridge10 : q11EdgeS002G037082P00AtanPositive.hi = N3.frac (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24b9f05d2df53250
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1621757854366 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370453791442926986586773971236275925805473007374421929294740727541152984861347665272400944989201534663577963476068480349081283660175286847809056601171354468587535535676850176 rfl
  have hInt13 : (621387571056610068481579642883096612527870969768332229377345469249248246751349174773830240716607900195826224957448648014284246558198060166855574719697315732549524121776437401 : Int) * 1099511627776 < ((1621757854366 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50831579793306472083923542745436085084808823951320509111758871532819434735933949941075915893142330361741152771148500789804977257280163238154324899581336731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P00AtanPositive.lo) = N3.frac (1621757854366) 1099511627776 := root129_rdn_cert (1621757854366 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1621757854368 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 374708611169549804688559499342752836932471781636938190201594999584888024419536177726621750402195760218517500469406884523402253663118421097327685734546013283696921888300204031 rfl
  have hInt17 : (621387571056997095030651800784608724969147399915247602389205333139628097634165662874587610298730544607451138158261326650387397801815752138632303929525617206079431056135669607 : Int) * 1099511627776 ≤ (1621757854368 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46576760066683653982138014638959173957810049688804248204904599489084395177745437486855110480148104806801615777810096615484007254337028988635695766206677916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G037082P00AtanPositive.hi) = N3.frac (1621757854368) 1099511627776 := root129_rup_cert (1621757854368 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P00AtanValue.lo = N3.frac (810878927183) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082P00AtanValue.hi = N3.frac (50679932949) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621757854366 : Int) * 549755813888 = (810878927183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P00AtanPositive.lo) = q11EdgeS002G037082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621757854368 : Int) * 34359738368 = (50679932949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P00AtanPositive.hi) = q11EdgeS002G037082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P00 : EV := ⟨⟨((-222730719193 : Rat) / 1099511627776), ((-111365359595 : Rat) / 549755813888)⟩, ⟨((1678708035617 : Rat) / 2199023255552), ((1678708035619 : Rat) / 2199023255552)⟩, ⟨((810878927183 : Rat) / 549755813888), ((50679932949 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G037082P00AtU_exact : edge q11EdgeS002G037082P00U q11EdgeS002G037082Y = q11EdgeS002G037082P00 := by
  refine q11Edge082_exact q11EdgeS002G037082P00U q11EdgeS002G037082Y q11EdgeS002G037082P00LogArgument q11EdgeS002G037082P00AtanArgument q11EdgeS002G037082P00LogValue q11EdgeS002G037082P00AtanValue q11EdgeS002G037082P00
    q11EdgeS002G037082P00LogArgument_exact q11EdgeS002G037082P00AtanArgument_exact q11EdgeS002G037082P00LogValue_exact q11EdgeS002G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P00U = N3.frac (10765659751465643843199) (5040830206232774005000) := rfl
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
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (10765659751465643843199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10765659751465643843199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P00LogValue.lo = N3.frac (1678708035617) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P00LogValue.hi = N3.frac (1678708035619) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1678708035617 : Int) * (2199023255552 : Int) = (1678708035617 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) = N3.frac (1678708035617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1678708035619 : Int) * (2199023255552 : Int) = (1678708035619 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) = N3.frac (1678708035619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P00AtanValue.lo = N3.frac (810878927183) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082P00AtanValue.hi = N3.frac (50679932949) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1678708035617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-520315219935 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-520315219935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10765659751465643843199 : Int) * (-520315219935 : Int) * (2216980570158970850798995505152000 : Int) = (-1120307324265844782974093267794413 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1120307324265844782974093267794413) (2216980570158970850798995505152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (333080013545518457151291392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (810878927183 : Int) * (333080013545518457151291392 : Int) = (100842582542229381147578125 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.lo) = N3.frac (100842582542229381147578125) (333080013545518457151291392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (333080013545518457151291392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1120307324265844782974093267794413 : Int) * 333080013545518457151291392 + (100842582542229381147578125 : Int) * 2216980570158970850798995505152000) * (2216980570158970850798995505152000 : Int) = (-449099094864766022055813267794413 : Int) * 2216980570158970850798995505152000 * 333080013545518457151291392 := rfl
  have hBridge57 : ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.lo)) = N3.frac (-449099094864766022055813267794413) (2216980570158970850798995505152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1678708035619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-520315219933 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-520315219933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10765659751465643843199 : Int) * (-520315219933 : Int) * (11084902850794854253994977525760000 : Int) = (-5601536621307692595367535051285667 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5601536621307692595367535051285667) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270627511005733746435424256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (50679932949 : Int) * (270627511005733746435424256 : Int) = (81934598315662416364921875 : Int) * 1008166041246554801 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.hi) = N3.frac (81934598315662416364921875) (270627511005733746435424256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270627511005733746435424256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (852684834676527250307305963520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5601536621307692595367535051285667 : Int) * 270627511005733746435424256 + (81934598315662416364921875 : Int) * 11084902850794854253994977525760000) * (852684834676527250307305963520000 : Int) = (-172730421099858463158487311637359 : Int) * 11084902850794854253994977525760000 * 270627511005733746435424256 := rfl
  have hBridge77 : ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.hi)) = N3.frac (-172730421099858463158487311637359) (852684834676527250307305963520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2216980570158970850798995505152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-222730719193 : Int) * 2216980570158970850798995505152000 ≤ (-449099094864766022055813267794413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 927640439219803548346461833920512 rfl
  have hInt80 : (-449099094864766022055813267794413 : Int) * 1099511627776 < ((-222730719193 : Int)+1) * 2216980570158970850798995505152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289340130939167302452533671231487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.lo))) = N3.frac (-222730719193) 1099511627776 := root129_rdn_cert (-222730719193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (852684834676527250307305963520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-222730719190 : Int)-1) * 852684834676527250307305963520000 < (-172730421099858463158487311637359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822535236657822728258028008636415 rfl
  have hInt84 : (-172730421099858463158487311637359 : Int) * 1099511627776 ≤ (-222730719190 : Int) * 852684834676527250307305963520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30149598018704522049277954883584 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.hi))) = N3.frac (-222730719190) 1099511627776 := root129_rup_cert (-222730719190 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P00.g.lo = N3.frac (-222730719193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-222730719193 : Int) * 1099511627776 = (-222730719193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.lo))) = q11EdgeS002G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P00.g.hi = N3.frac (-111365359595) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-222730719190 : Int) * 549755813888 = (-111365359595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P00AtanValue.hi))) = q11EdgeS002G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P00.l.lo = N3.frac (1678708035617) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1678708035617 : Int) * 2199023255552 = (1678708035617 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.lo) = q11EdgeS002G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P00.l.hi = N3.frac (1678708035619) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1678708035619 : Int) * 2199023255552 = (1678708035619 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P00LogValue.hi) = q11EdgeS002G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P00.a.lo = N3.frac (810878927183) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (810878927183 : Int) * 549755813888 = (810878927183 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082P00AtanValue.lo = q11EdgeS002G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P00.a.hi = N3.frac (50679932949) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50679932949 : Int) * 34359738368 = (50679932949 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G037082P00AtanValue.hi = q11EdgeS002G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P00_exact : edge (q11EdgeS002G037082X - pinnedEdge 0) q11EdgeS002G037082Y = q11EdgeS002G037082P00 := by
  rw [q11EdgeS002G037082P00U_exact]
  exact q11EdgeS002G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
