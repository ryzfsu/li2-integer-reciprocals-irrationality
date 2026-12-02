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
def q11EdgeS002G037082P08U : Rat := ((5724829545232869838199 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082P08LogArgument : Rat := ((33844261744497638082878737940452828439563601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082P08AtanArgument : Rat := ((5724829545232869838199 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082P08U_exact : q11EdgeS002G037082X - pinnedEdge 8 = q11EdgeS002G037082P08U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (40 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (5724829545232869838199 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 8) = N3.frac (5724829545232869838199) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P08U = N3.frac (5724829545232869838199) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5724829545232869838199 : Int) * 5040830206232774005000 = (5724829545232869838199 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 8) = q11EdgeS002G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P08LogArgument_exact : q11EdgeS002G037082P08U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P08LogArgument := by
  have hBridge1 : q11EdgeS002G037082P08U = N3.frac (5724829545232869838199) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5724829545232869838199 : Int) * (5724829545232869838199 : Int) * (25409969168068750907205373797403740025000000 : Int) = (32773673321971187284776237940452828439563601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082P08U * q11EdgeS002G037082P08U) = N3.frac (32773673321971187284776237940452828439563601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08U ^ 2) = (q11EdgeS002G037082P08U * q11EdgeS002G037082P08U) := pow_two q11EdgeS002G037082P08U
  have hBridge8 : (q11EdgeS002G037082P08U ^ 2) = N3.frac (32773673321971187284776237940452828439563601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32773673321971187284776237940452828439563601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P08U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P08LogArgument = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 = (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P08U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P08AtanArgument_exact : q11EdgeS002G037082P08U / q11EdgeS002G037082Y = q11EdgeS002G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P08U = N3.frac (5724829545232869838199) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5724829545232869838199 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (5724829545232869838199 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P08U / q11EdgeS002G037082Y) = N3.frac (5724829545232869838199) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P08AtanArgument = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5724829545232869838199 : Int) * 1034692428950000000000 = (5724829545232869838199 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P08U / q11EdgeS002G037082Y) = q11EdgeS002G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P08LogK : Int := 0
def q11EdgeS002G037082P08LogDown : Rat := ((366117714227 : Rat) / 274877906944)
def q11EdgeS002G037082P08LogUp : Rat := ((1464470856909 : Rat) / 1099511627776)
def q11EdgeS002G037082P08LogY : Rat := ((91239807283 : Rat) / 640995621171)
theorem q11EdgeS002G037082P08LogK_exact : logRed q11EdgeS002G037082P08LogArgument = q11EdgeS002G037082P08LogK := by
  have hBridge1 : q11EdgeS002G037082P08LogArgument = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7691121929053215921268382938510956250603599 : Int) * 33844261744497638082878737940452828439563601 + (10244024380904291971185550160769628135204336 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P08LogArgument.num = (33844261744497638082878737940452828439563601 : Int) ∧ q11EdgeS002G037082P08LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-7691121929053215921268382938510956250603599) (10244024380904291971185550160769628135204336) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33844261744497638082878737940452828439563601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33844261744497638082878737940452828439563601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33844261744497638082878737940452828439563601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33844261744497638082878737940452828439563601 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P08LogArgument / pow2z (0 : Int)) = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33844261744497638082878737940452828439563601 : Int) * 3 ≤ (4 : Int) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107091438782089380185281368256474781309197 rfl
  have hBridge42 : (q11EdgeS002G037082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt45 : (2 : Int) * 25409969168068750907205373797403740025000000 ≤ (33844261744497638082878737940452828439563601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50712846897355412434225466226551005268690803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33844261744497638082878737940452828439563601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G037082P08LogDown_exact : rdn (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK) = q11EdgeS002G037082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogArgument = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33844261744497638082878737940452828439563601 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK) = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25409969168068750907205373797403740025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464470856908 : Int) * 25409969168068750907205373797403740025000000 ≤ (33844261744497638082878737940452828439563601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2099947361072992301514016072033631890181376 rfl
  have hInt18 : (33844261744497638082878737940452828439563601 : Int) * 1099511627776 < ((1464470856908 : Int)+1) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23310021806995758605691357725370108134818623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK)) = N3.frac (1464470856908) 1099511627776 := root129_rdn_cert (1464470856908 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P08LogDown = N3.frac (366117714227) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464470856908 : Int) * 274877906944 = (366117714227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK)) = q11EdgeS002G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P08LogUp_exact : rup (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK) = q11EdgeS002G037082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogArgument = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33844261744497638082878737940452828439563601 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (33844261744497638082878737940452828439563601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK) = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25409969168068750907205373797403740025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464470856909 : Int)-1) * 25409969168068750907205373797403740025000000 < (33844261744497638082878737940452828439563601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2099947361072992301514016072033631890181375 rfl
  have hInt18 : (33844261744497638082878737940452828439563601 : Int) * 1099511627776 ≤ (1464470856909 : Int) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23310021806995758605691357725370108134818624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK)) = N3.frac (1464470856909) 1099511627776 := root129_rup_cert (1464470856909 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P08LogUp = N3.frac (1464470856909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464470856909 : Int) * 1099511627776 = (1464470856909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P08LogArgument / pow2z q11EdgeS002G037082P08LogK)) = q11EdgeS002G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P08LogY_exact : logCoordinate q11EdgeS002G037082P08LogDown = q11EdgeS002G037082P08LogY := by
  have hBridge1 : q11EdgeS002G037082P08LogDown = N3.frac (366117714227) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366117714227 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (91239807283 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P08LogDown - (1 : Rat)) = N3.frac (91239807283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366117714227 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (640995621171 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P08LogDown + (1 : Rat)) = N3.frac (640995621171) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91239807283 : Int) * 274877906944 * (640995621171 : Int) = (91239807283 : Int) * 274877906944 * (640995621171 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P08LogDown - (1 : Rat)) / (q11EdgeS002G037082P08LogDown + (1 : Rat))) = N3.frac (91239807283) (640995621171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P08LogDown = ((q11EdgeS002G037082P08LogDown - (1 : Rat)) / (q11EdgeS002G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P08LogDown = N3.frac (91239807283) (640995621171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt23 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91239807283 : Int) * 640995621171 = (91239807283 : Int) * 640995621171 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P08LogDown = q11EdgeS002G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P08LogH0 : Rat := ((1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924 : Rat) / 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795)
def q11EdgeS002G037082P08LogH1 : Rat := ((1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361 : Rat) / 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995)
def q11EdgeS002G037082P08LogH2 : Rat := ((1806505044268409714288366820025526590638680664577620452479605395367564064 : Rat) / 8901636405576250710252316695228836371820475616487583981065459858350050195)
def q11EdgeS002G037082P08LogH3 : Rat := ((628917690781728790630400888075402668934912991245 : Rat) / 4333010299997990000233314892286193267838492442079)
def q11EdgeS002G037082P08LogH4 : Rat := ((170168576735618829485276 : Rat) / 1506543083321452525841217)
def q11EdgeS002G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P08LogP1 : Rat := ((8324702433038979842089 : Rat) / 410875386360396143411241)
def q11EdgeS002G037082P08LogP2 : Rat := ((69300670598645110661554027633163283375883921 : Rat) / 168818583116804805203895385413747789656045160081)
def q11EdgeS002G037082P08LogP3 : Rat := ((576907461143773848424390044909682922925971977879824507071374150969 : Rat) / 69363400562931823716251818404380543157042667141461693358951635259870521)
def q11EdgeS002G037082P08LogP4 : Rat := ((4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241 : Rat) / 28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561)
def q11EdgeS002G037082P08LogP5 : Rat := ((39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449 : Rat) / 11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201)
def q11EdgeS002G037082P08LogP6 : Rat := ((332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961 : Rat) / 4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441)
theorem q11EdgeS002G037082P08LogH6_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 6 0 = q11EdgeS002G037082P08LogH6 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P08LogH5_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 5 1 = q11EdgeS002G037082P08LogH5 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410875386360396143411241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH6)) = q11EdgeS002G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 5 0 q11EdgeS002G037082P08LogH6 q11EdgeS002G037082P08LogH5 q11EdgeS002G037082P08LogH6_exact hBridge32
theorem q11EdgeS002G037082P08LogH4_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 4 2 = q11EdgeS002G037082P08LogH4 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH4 = N3.frac (170168576735618829485276) (1506543083321452525841217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4519629249964357577523651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (1 : Int) * (4519629249964357577523651 : Int) = (8324702433038979842089 : Int) * 410875386360396143411241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH5) = N3.frac (8324702433038979842089) (4519629249964357577523651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4519629249964357577523651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1506543083321452525841217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4519629249964357577523651 + (8324702433038979842089 : Int) * 9) * (1506543083321452525841217 : Int) = (170168576735618829485276 : Int) * 9 * 4519629249964357577523651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH5)) = N3.frac (170168576735618829485276) (1506543083321452525841217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1506543083321452525841217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1506543083321452525841217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170168576735618829485276 : Int) * 1506543083321452525841217 = (170168576735618829485276 : Int) * 1506543083321452525841217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH5)) = q11EdgeS002G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 4 1 q11EdgeS002G037082P08LogH5 q11EdgeS002G037082P08LogH4 q11EdgeS002G037082P08LogH5_exact hBridge32
theorem q11EdgeS002G037082P08LogH3_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 3 3 = q11EdgeS002G037082P08LogH3 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH3 = N3.frac (628917690781728790630400888075402668934912991245) (4333010299997990000233314892286193267838492442079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH4 = N3.frac (170168576735618829485276) (1506543083321452525841217) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1506543083321452525841217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619001471428284285747616413183741895405498920297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (170168576735618829485276 : Int) * (619001471428284285747616413183741895405498920297 : Int) = (1416602764777786411826353555951539075630581564 : Int) * 410875386360396143411241 * 1506543083321452525841217 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH4) = N3.frac (1416602764777786411826353555951539075630581564) (619001471428284285747616413183741895405498920297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619001471428284285747616413183741895405498920297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4333010299997990000233314892286193267838492442079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 619001471428284285747616413183741895405498920297 + (1416602764777786411826353555951539075630581564 : Int) * 7) * (4333010299997990000233314892286193267838492442079 : Int) = (628917690781728790630400888075402668934912991245 : Int) * 7 * 619001471428284285747616413183741895405498920297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH4)) = N3.frac (628917690781728790630400888075402668934912991245) (4333010299997990000233314892286193267838492442079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4333010299997990000233314892286193267838492442079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4333010299997990000233314892286193267838492442079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (628917690781728790630400888075402668934912991245 : Int) * 4333010299997990000233314892286193267838492442079 = (628917690781728790630400888075402668934912991245 : Int) * 4333010299997990000233314892286193267838492442079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH4)) = q11EdgeS002G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 3 2 q11EdgeS002G037082P08LogH4 q11EdgeS002G037082P08LogH3 q11EdgeS002G037082P08LogH4_exact hBridge32
theorem q11EdgeS002G037082P08LogH2_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 2 4 = q11EdgeS002G037082P08LogH2 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH2 = N3.frac (1806505044268409714288366820025526590638680664577620452479605395367564064) (8901636405576250710252316695228836371820475616487583981065459858350050195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH3 = N3.frac (628917690781728790630400888075402668934912991245) (4333010299997990000233314892286193267838492442079) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4333010299997990000233314892286193267838492442079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1780327281115250142050463339045767274364095123297516796213091971670010039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (628917690781728790630400888075402668934912991245 : Int) * (1780327281115250142050463339045767274364095123297516796213091971670010039 : Int) = (5235552630631914447580696195951863254917108256020731253302684739510805 : Int) * 410875386360396143411241 * 4333010299997990000233314892286193267838492442079 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH3) = N3.frac (5235552630631914447580696195951863254917108256020731253302684739510805) (1780327281115250142050463339045767274364095123297516796213091971670010039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1780327281115250142050463339045767274364095123297516796213091971670010039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8901636405576250710252316695228836371820475616487583981065459858350050195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1780327281115250142050463339045767274364095123297516796213091971670010039 + (5235552630631914447580696195951863254917108256020731253302684739510805 : Int) * 5) * (8901636405576250710252316695228836371820475616487583981065459858350050195 : Int) = (1806505044268409714288366820025526590638680664577620452479605395367564064 : Int) * 5 * 1780327281115250142050463339045767274364095123297516796213091971670010039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH3)) = N3.frac (1806505044268409714288366820025526590638680664577620452479605395367564064) (8901636405576250710252316695228836371820475616487583981065459858350050195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8901636405576250710252316695228836371820475616487583981065459858350050195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8901636405576250710252316695228836371820475616487583981065459858350050195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1806505044268409714288366820025526590638680664577620452479605395367564064 : Int) * 8901636405576250710252316695228836371820475616487583981065459858350050195 = (1806505044268409714288366820025526590638680664577620452479605395367564064 : Int) * 8901636405576250710252316695228836371820475616487583981065459858350050195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH3)) = q11EdgeS002G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 2 3 q11EdgeS002G037082P08LogH3 q11EdgeS002G037082P08LogH2 q11EdgeS002G037082P08LogH3_exact hBridge32
theorem q11EdgeS002G037082P08LogH1_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 1 5 = q11EdgeS002G037082P08LogH1 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH1 = N3.frac (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361) (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH2 = N3.frac (1806505044268409714288366820025526590638680664577620452479605395367564064) (8901636405576250710252316695228836371820475616487583981065459858350050195) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8901636405576250710252316695228836371820475616487583981065459858350050195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (1806505044268409714288366820025526590638680664577620452479605395367564064 : Int) * (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) = (15038616937318420334935766695457088476850322061771540216068065138817319239668627771327311089696 : Int) * 410875386360396143411241 * 8901636405576250710252316695228836371820475616487583981065459858350050195 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH2) = N3.frac (15038616937318420334935766695457088476850322061771540216068065138817319239668627771327311089696) (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 + (15038616937318420334935766695457088476850322061771540216068065138817319239668627771327311089696 : Int) * 3) * (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) = (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361 : Int) * 3 * 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH2)) = N3.frac (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361) (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361 : Int) * 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 = (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361 : Int) * 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH2)) = q11EdgeS002G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 1 4 q11EdgeS002G037082P08LogH2 q11EdgeS002G037082P08LogH1 q11EdgeS002G037082P08LogH2_exact hBridge32
theorem q11EdgeS002G037082P08LogH0_exact : hsum (q11EdgeS002G037082P08LogY ^ 2) 0 6 = q11EdgeS002G037082P08LogH0 := by
  have hBridge1 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt2 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge6 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge8 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P08LogH0 = N3.frac (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924) (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P08LogH1 = N3.frac (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361) (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995) := rfl
  have hInt19 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8324702433038979842089 : Int) * (1234193049397621751543761461691430726714326836219351284022462797716027147379010455018704270170361 : Int) * (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) = (10274289881160179629662933218561617079679530502004233129673235357615813025463945796095915456164402671180943664908124129 : Int) * 410875386360396143411241 * 3657463297380909993626477084987920914712429542472739231419184197731629484418025481742130877241995 := rfl
  have hBridge23 : ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH1) = N3.frac (10274289881160179629662933218561617079679530502004233129673235357615813025463945796095915456164402671180943664908124129) (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 + (10274289881160179629662933218561617079679530502004233129673235357615813025463945796095915456164402671180943664908124129 : Int) * 1) * (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) = (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924 : Int) * 1 * 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH1)) = N3.frac (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924) (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924 : Int) * 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 = (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924 : Int) * 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P08LogY ^ 2) * q11EdgeS002G037082P08LogH1)) = q11EdgeS002G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 0 5 q11EdgeS002G037082P08LogH1 q11EdgeS002G037082P08LogH0 q11EdgeS002G037082P08LogH1_exact hBridge32
theorem q11EdgeS002G037082P08LogP0_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P08LogP0 := by
  have hBridge1 : q11EdgeS002G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P08LogP1_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P08LogP1 := by
  have hBridge1 : q11EdgeS002G037082P08LogP1 = N3.frac (8324702433038979842089) (410875386360396143411241) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8324702433038979842089 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 1 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP0 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8324702433038979842089 : Int) * 410875386360396143411241 = (8324702433038979842089 : Int) * 410875386360396143411241 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP0 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 0 q11EdgeS002G037082P08LogP0 q11EdgeS002G037082P08LogP1 q11EdgeS002G037082P08LogP0_exact hBridge19
theorem q11EdgeS002G037082P08LogP2_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P08LogP2 := by
  have hBridge1 : q11EdgeS002G037082P08LogP2 = N3.frac (69300670598645110661554027633163283375883921) (168818583116804805203895385413747789656045160081) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP1 = N3.frac (8324702433038979842089) (410875386360396143411241) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168818583116804805203895385413747789656045160081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8324702433038979842089 : Int) * (8324702433038979842089 : Int) * (168818583116804805203895385413747789656045160081 : Int) = (69300670598645110661554027633163283375883921 : Int) * 410875386360396143411241 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP1 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (69300670598645110661554027633163283375883921) (168818583116804805203895385413747789656045160081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168818583116804805203895385413747789656045160081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168818583116804805203895385413747789656045160081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69300670598645110661554027633163283375883921 : Int) * 168818583116804805203895385413747789656045160081 = (69300670598645110661554027633163283375883921 : Int) * 168818583116804805203895385413747789656045160081 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP1 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 1 q11EdgeS002G037082P08LogP1 q11EdgeS002G037082P08LogP2 q11EdgeS002G037082P08LogP1_exact hBridge19
theorem q11EdgeS002G037082P08LogP3_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P08LogP3 := by
  have hBridge1 : q11EdgeS002G037082P08LogP3 = N3.frac (576907461143773848424390044909682922925971977879824507071374150969) (69363400562931823716251818404380543157042667141461693358951635259870521) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP2 = N3.frac (69300670598645110661554027633163283375883921) (168818583116804805203895385413747789656045160081) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (168818583116804805203895385413747789656045160081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69363400562931823716251818404380543157042667141461693358951635259870521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69300670598645110661554027633163283375883921 : Int) * (8324702433038979842089 : Int) * (69363400562931823716251818404380543157042667141461693358951635259870521 : Int) = (576907461143773848424390044909682922925971977879824507071374150969 : Int) * 168818583116804805203895385413747789656045160081 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP2 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (576907461143773848424390044909682922925971977879824507071374150969) (69363400562931823716251818404380543157042667141461693358951635259870521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69363400562931823716251818404380543157042667141461693358951635259870521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69363400562931823716251818404380543157042667141461693358951635259870521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576907461143773848424390044909682922925971977879824507071374150969 : Int) * 69363400562931823716251818404380543157042667141461693358951635259870521 = (576907461143773848424390044909682922925971977879824507071374150969 : Int) * 69363400562931823716251818404380543157042667141461693358951635259870521 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP2 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 2 q11EdgeS002G037082P08LogP2 q11EdgeS002G037082P08LogP3 q11EdgeS002G037082P08LogP2_exact hBridge19
theorem q11EdgeS002G037082P08LogP4_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P08LogP4 := by
  have hBridge1 : q11EdgeS002G037082P08LogP4 = N3.frac (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241) (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP3 = N3.frac (576907461143773848424390044909682922925971977879824507071374150969) (69363400562931823716251818404380543157042667141461693358951635259870521) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (69363400562931823716251818404380543157042667141461693358951635259870521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576907461143773848424390044909682922925971977879824507071374150969 : Int) * (8324702433038979842089 : Int) * (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 : Int) = (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241 : Int) * 69363400562931823716251818404380543157042667141461693358951635259870521 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP3 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241) (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241 : Int) * 28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 = (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241 : Int) * 28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP3 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 3 q11EdgeS002G037082P08LogP3 q11EdgeS002G037082P08LogP4 q11EdgeS002G037082P08LogP3_exact hBridge19
theorem q11EdgeS002G037082P08LogP5_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P08LogP5 := by
  have hBridge1 : q11EdgeS002G037082P08LogP5 = N3.frac (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449) (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP4 = N3.frac (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241) (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4802582945421914880515643231337727239147113461748711601164688659529618035834008066334241 : Int) * (8324702433038979842089 : Int) * (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 : Int) = (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449 : Int) * 28499714005565532417868652610295487647109840590696669335733902839467242735724873883704915926561 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP4 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449) (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449 : Int) * 11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 = (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449 : Int) * 11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP4 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 4 q11EdgeS002G037082P08LogP4 q11EdgeS002G037082P08LogP5 q11EdgeS002G037082P08LogP4_exact hBridge19
theorem q11EdgeS002G037082P08LogP6_exact : (q11EdgeS002G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P08LogP6 := by
  have hBridge1 : q11EdgeS002G037082P08LogP6 = N3.frac (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961) (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441) := rfl
  have hBridge2 : q11EdgeS002G037082P08LogP5 = N3.frac (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449) (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201) := rfl
  have hBridge3 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hInt4 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge8 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge10 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge9.trans hBridge8
  have hInt11 : (11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39980073930625324942179350249999658868470154583956660322610140237686321810899361730009577421750013951273669449 : Int) * (8324702433038979842089 : Int) * (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 : Int) = (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961 : Int) * 11709831003197531296416445243059167859478585943534020303951050188356159045373941941173937668154213638426548984777872201 * 410875386360396143411241 := rfl
  have hBridge15 : (q11EdgeS002G037082P08LogP5 * (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961) (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961 : Int) * 4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 = (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961 : Int) * 4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 := rfl
  have hBridge19 : (q11EdgeS002G037082P08LogP5 * (q11EdgeS002G037082P08LogY ^ 2)) = q11EdgeS002G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08LogY ^ 2) 5 q11EdgeS002G037082P08LogP5 q11EdgeS002G037082P08LogP6 q11EdgeS002G037082P08LogP5_exact hBridge19
def q11EdgeS002G037082P08LogPositive : QI := ⟨((9848458997 : Rat) / 34359738368), ((157575343975 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P08LogPositive_exact : logPos q11EdgeS002G037082P08LogArgument q11EdgeS002G037082P08LogK = q11EdgeS002G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P08LogArgument q11EdgeS002G037082P08LogK q11EdgeS002G037082P08LogDown q11EdgeS002G037082P08LogUp q11EdgeS002G037082P08LogY q11EdgeS002G037082P08LogH0 q11EdgeS002G037082P08LogP6 q11EdgeS002G037082P08LogPositive
    q11EdgeS002G037082P08LogDown_exact q11EdgeS002G037082P08LogUp_exact q11EdgeS002G037082P08LogY_exact q11EdgeS002G037082P08LogH0_exact q11EdgeS002G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08LogDown = N3.frac (366117714227) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G037082P08LogUp = N3.frac (1464470856909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P08LogY = N3.frac (91239807283) (640995621171) := rfl
  have hBridge7 : q11EdgeS002G037082P08LogH0 = N3.frac (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924) (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795) := rfl
  have hBridge8 : q11EdgeS002G037082P08LogP6 = N3.frac (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961) (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (366117714227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366117714226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (640995621171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640995621170 rfl
  have hInt15 : (0 : Int) * 640995621171 ≤ (91239807283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91239807283 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91239807283 : Int) * (1513035935291510029336440072744488159046098059922203505470058009529989557181786494913417916202621819602588063378068389924 : Int) * (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) = (138049107148251033502718468606485600531841440100422033811795129116346824606268708393552310445166657999870926550651149865459859016492 : Int) * 640995621171 * 1502761645410349849706777139525926541966418529420199272340384774172373744156322549117322000746457416931407119713160265795 := rfl
  have hBridge21 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0) = N3.frac (138049107148251033502718468606485600531841440100422033811795129116346824606268708393552310445166657999870926550651149865459859016492) (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (138049107148251033502718468606485600531841440100422033811795129116346824606268708393552310445166657999870926550651149865459859016492 : Int) * (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) = (276098214296502067005436937212971201063682880200844067623590258232693649212537416787104620890333315999741853101302299730919718032984 : Int) * 1 * 963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) = N3.frac (276098214296502067005436937212971201063682880200844067623590258232693649212537416787104620890333315999741853101302299730919718032984) (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3084010269657792990986310010154989727175854048623025778465942434085434337018788954744324790699623205923624410058391067703039842061770352530049055802617411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91239807283 : Int) * (332822218723354932726098342055801782559785132227946948000879249459333676532790040262861911915450871438309294808782263992545603638961 : Int) * (3084010269657792990986310010154989727175854048623025778465942434085434337018788954744324790699623205923624410058391067703039842061770352530049055802617411 : Int) = (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 640995621171 * 4811281337653730839211960913926031970340874733830258411361234940078729745745526970178536802826447721770476571844848178639227870036357684811441 := rfl
  have hBridge31 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) = N3.frac (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963) (3084010269657792990986310010154989727175854048623025778465942434085434337018788954744324790699623205923624410058391067703039842061770352530049055802617411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (640995621171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91239807283 : Int) * (91239807283 : Int) * (410875386360396143411241 : Int) = (8324702433038979842089 : Int) * 640995621171 * 640995621171 := rfl
  have hBridge36 : (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) = N3.frac (8324702433038979842089) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082P08LogY ^ 2) = (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogY) := pow_two q11EdgeS002G037082P08LogY
  have hBridge38 : (q11EdgeS002G037082P08LogY ^ 2) = N3.frac (8324702433038979842089) (410875386360396143411241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 410875386360396143411241 - (8324702433038979842089 : Int) * 1) * (410875386360396143411241 : Int) = (402550683927357163569152 : Int) * 1 * 410875386360396143411241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2)) = N3.frac (402550683927357163569152) (410875386360396143411241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3084010269657792990986310010154989727175854048623025778465942434085434337018788954744324790699623205923624410058391067703039842061770352530049055802617411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (410875386360396143411241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3021525466119772956352561690026662094077697024983217821973994324245788788356174660209351349496871897023168178354593331003436129560414003724741040398139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402550683927357163569152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 410875386360396143411241 * (3021525466119772956352561690026662094077697024983217821973994324245788788356174660209351349496871897023168178354593331003436129560414003724741040398139392 : Int) = (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 3084010269657792990986310010154989727175854048623025778465942434085434337018788954744324790699623205923624410058391067703039842061770352530049055802617411 * (402550683927357163569152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))) = N3.frac (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963) (3021525466119772956352561690026662094077697024983217821973994324245788788356174660209351349496871897023168178354593331003436129560414003724741040398139392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3021525466119772956352561690026662094077697024983217821973994324245788788356174660209351349496871897023168178354593331003436129560414003724741040398139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * (1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 : Int) = (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 1 * 3021525466119772956352561690026662094077697024983217821973994324245788788356174660209351349496871897023168178354593331003436129560414003724741040398139392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2)))) = N3.frac (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963) (1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G037082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G037082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464470856909 : Int) * 274877906944 - (366117714227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464470856908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (366117714227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1464470856908 : Int) = (1 : Int) * 1099511627776 * (366117714227 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) / q11EdgeS002G037082P08LogDown) = N3.frac (1) (1464470856908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((276098214296502067005436937212971201063682880200844067623590258232693649212537416787104620890333315999741853101302299730919718032984 : Int) * 1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 - (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945) * (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) = (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597 : Int) * 963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 * 1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) = N3.frac (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597) (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597 : Int) * 1 + (0 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) * (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) = (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogK : Rat) * L2.lo)) = N3.frac (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597) (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((276098214296502067005436937212971201063682880200844067623590258232693649212537416787104620890333315999741853101302299730919718032984 : Int) * 1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 + (30366635095819378353136642553677168672802665890366551962348244835223286592443622903885331505206658900085749081700926102588291024607705150352963 : Int) * 963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945) * (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) = (166715287505959547202584139166343089718702330081049245979134085634375301179779717827412648965263487387927240719272528454090820808244850025002569516337255107 : Int) * 963263634371761243105222104758883820227080445087864971048427137269771265563053003698491973624499997643647439399629123916741489145945 * 1510762733059886478176280845013331047038848512491608910986997162122894394178087330104675674748435948511584089177296665501718064780207001862370520199069696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) = N3.frac (166715287505959547202584139166343089718702330081049245979134085634375301179779717827412648965263487387927240719272528454090820808244850025002569516337255107) (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464470856908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((166715287505959547202584139166343089718702330081049245979134085634375301179779717827412648965263487387927240719272528454090820808244850025002569516337255107 : Int) * 1464470856908 + (1 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) * (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) = (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 * 1464470856908 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) / q11EdgeS002G037082P08LogDown)) = N3.frac (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227) (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227 : Int) * 1 + (0 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) * (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Int) = (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) / q11EdgeS002G037082P08LogDown)) + ((q11EdgeS002G037082P08LogK : Rat) * L2.hi)) = N3.frac (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227) (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315150687904 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 ≤ (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445413015842304983052376745512046942147164617174200691343837754195807809728222044259241674490428021556578094138231905540141238346020110430460047534359314432 rfl
  have hInt114 : (166715287482577238178803217834427874952370910202991193243551840623367152656657787151231059329271782128918113366206501661181107709251865936054636550565473597 : Int) * 1099511627776 < ((315150687904 : Int)+1) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136230636385751311045491379818085510962792060135068739386156153221506532030341577831058460287719818620381780195027310678020216594359585286552602742282518527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogK : Rat) * L2.lo))) = N3.frac (315150687904) 1099511627776 := root129_rdn_cert (315150687904 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315150687950 : Int)-1) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 < (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417262175986529035282345629835887306530836958517613800965155078332581978061811482595919778874896509473454772057712701581066879727420499212510807262454874111 rfl
  have hInt118 : (166715287506356717040061209506668584223670876510489775944434582008498531392913724577652057958236248034765870038398756564270873508572997492788314099954668227 : Int) * 1099511627776 ≤ (315150687950 : Int) * 581643652228056294097868125330132453109956677309269430729993907417314341758563622090300134778147840176959874333259216218161454940379695717012650276641832960 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164381476241527258815522495494245146579119718791655629764838829084732363696752139494380355903251330703505102275546514637094575212959196504501843014186958848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) / q11EdgeS002G037082P08LogDown)) + ((q11EdgeS002G037082P08LogK : Rat) * L2.hi))) = N3.frac (315150687950) 1099511627776 := root129_rup_cert (315150687950 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082P08LogPositive.lo = N3.frac (9848458997) (34359738368) := rfl
  have hBridge121 : q11EdgeS002G037082P08LogPositive.hi = N3.frac (157575343975) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315150687904 : Int) * 34359738368 = (9848458997 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogK : Rat) * L2.lo))) = q11EdgeS002G037082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315150687950 : Int) * 549755813888 = (157575343975 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P08LogY * q11EdgeS002G037082P08LogP6) / ((1 : Rat) - (q11EdgeS002G037082P08LogY ^ 2))))) + ((q11EdgeS002G037082P08LogUp - q11EdgeS002G037082P08LogDown) / q11EdgeS002G037082P08LogDown)) + ((q11EdgeS002G037082P08LogK : Rat) * L2.hi))) = q11EdgeS002G037082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082P08LogValue : QI := ⟨((9848458997 : Rat) / 34359738368), ((157575343975 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P08LogValue_exact : logI q11EdgeS002G037082P08LogArgument = q11EdgeS002G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P08LogArgument q11EdgeS002G037082P08LogK q11EdgeS002G037082P08LogPositive q11EdgeS002G037082P08LogValue q11EdgeS002G037082P08LogK_exact q11EdgeS002G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08LogArgument = N3.frac (33844261744497638082878737940452828439563601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (33844261744497638082878737940452828439563601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33844261744497638082878737940452828439563600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P08LogPositive.lo = N3.frac (9848458997) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G037082P08LogPositive.hi = N3.frac (157575343975) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G037082P08LogValue.lo = N3.frac (9848458997) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G037082P08LogValue.hi = N3.frac (157575343975) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9848458997 : Int) * 34359738368 = (9848458997 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G037082P08LogPositive.lo = q11EdgeS002G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157575343975 : Int) * 549755813888 = (157575343975 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G037082P08LogPositive.hi = q11EdgeS002G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P08AtanMagnitude : Rat := ((5724829545232869838199 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082P08AtanReduced : Rat := ((1034692428950000000000 : Rat) / 5724829545232869838199)
def q11EdgeS002G037082P08AtanRatio : Rat := ((-1586059829432869838199 : Rat) / 23934010609881479352796)
def q11EdgeS002G037082P08AtanDown : Rat := ((-9107809245 : Rat) / 137438953472)
def q11EdgeS002G037082P08AtanUp : Rat := ((-72862473959 : Rat) / 1099511627776)
def q11EdgeS002G037082P08AtanIndex : Nat := 1
theorem q11EdgeS002G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P08AtanArgument = q11EdgeS002G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P08AtanArgument = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (5724829545232869838199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5724829545232869838199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P08AtanMagnitude = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5724829545232869838199 : Int) * 1034692428950000000000 = (5724829545232869838199 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P08AtanArgument = q11EdgeS002G037082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P08AtanMagnitude = q11EdgeS002G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P08AtanMagnitude = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (5724829545232869838199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4690137116282869838198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (5724829545232869838199 : Int) = (1034692428950000000000 : Int) * 1 * (5724829545232869838199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P08AtanMagnitude) = N3.frac (1034692428950000000000) (5724829545232869838199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P08AtanReduced = N3.frac (1034692428950000000000) (5724829545232869838199) := rfl
  have hInt14 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 5724829545232869838199 = (1034692428950000000000 : Int) * 5724829545232869838199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P08AtanMagnitude) = q11EdgeS002G037082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P08AtanIndex_exact : atIdx q11EdgeS002G037082P08AtanReduced = q11EdgeS002G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P08AtanReduced = N3.frac (1034692428950000000000) (5724829545232869838199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5724829545232869838199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5724829545232869838198 rfl
  have hInt12 : (1 : Int) * 5724829545232869838199 ≤ (1034692428950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2552709886367130161801 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5724829545232869838199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5724829545232869838198 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1034692428950000000000 : Int) * 8 < (3 : Int) * 5724829545232869838199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8896949204098609514596 rfl
  have hBridge25 : q11EdgeS002G037082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G037082P08AtanIndex]
theorem q11EdgeS002G037082P08AtanRatio_exact : (q11EdgeS002G037082P08AtanReduced - (q11EdgeS002G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P08AtanReduced * ((q11EdgeS002G037082P08AtanIndex : Rat) / 4)) = q11EdgeS002G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P08AtanReduced = N3.frac (1034692428950000000000) (5724829545232869838199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G037082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G037082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22899318180931479352796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 4 - (1 : Int) * 5724829545232869838199) * (22899318180931479352796 : Int) = (-1586059829432869838199 : Int) * 5724829545232869838199 * 4 := rfl
  have hBridge16 : (q11EdgeS002G037082P08AtanReduced - ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1586059829432869838199) (22899318180931479352796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (1 : Int) * (5724829545232869838199 : Int) = (258673107237500000000 : Int) * 5724829545232869838199 * 4 := rfl
  have hBridge22 : (q11EdgeS002G037082P08AtanReduced * ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (258673107237500000000) (5724829545232869838199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5724829545232869838199 + (258673107237500000000 : Int) * 1) * (5724829545232869838199 : Int) = (5983502652470369838199 : Int) * 1 * 5724829545232869838199 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P08AtanReduced * ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5983502652470369838199) (5724829545232869838199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22899318180931479352796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5724829545232869838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23934010609881479352796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5983502652470369838199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1586059829432869838199 : Int) * 5724829545232869838199 * (23934010609881479352796 : Int) = (-1586059829432869838199 : Int) * 22899318180931479352796 * (5983502652470369838199 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P08AtanReduced - ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P08AtanReduced * ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1586059829432869838199) (23934010609881479352796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P08AtanRatio = N3.frac (-1586059829432869838199) (23934010609881479352796) := rfl
  have hInt35 : (23934010609881479352796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23934010609881479352796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1586059829432869838199 : Int) * 23934010609881479352796 = (-1586059829432869838199 : Int) * 23934010609881479352796 := rfl
  have hBridge38 : ((q11EdgeS002G037082P08AtanReduced - ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P08AtanReduced * ((q11EdgeS002G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P08AtanDown_exact : rdn q11EdgeS002G037082P08AtanRatio = q11EdgeS002G037082P08AtanDown := by
  have hBridge1 : q11EdgeS002G037082P08AtanRatio = N3.frac (-1586059829432869838199) (23934010609881479352796) := rfl
  have hInt2 : 0 < (23934010609881479352796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-72862473960 : Int) * 23934010609881479352796 ≤ (-1586059829432869838199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10993377312059968976736 rfl
  have hInt4 : (-1586059829432869838199 : Int) * 1099511627776 < ((-72862473960 : Int)+1) * 23934010609881479352796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12940633297821510376059 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P08AtanRatio) = N3.frac (-72862473960) 1099511627776 := root129_rdn_cert (-72862473960 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72862473960 : Int) * 137438953472 = (-9107809245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P08AtanRatio) = q11EdgeS002G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P08AtanUp_exact : rup q11EdgeS002G037082P08AtanRatio = q11EdgeS002G037082P08AtanUp := by
  have hBridge1 : q11EdgeS002G037082P08AtanRatio = N3.frac (-1586059829432869838199) (23934010609881479352796) := rfl
  have hInt2 : 0 < (23934010609881479352796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-72862473959 : Int)-1) * 23934010609881479352796 < (-1586059829432869838199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10993377312059968976735 rfl
  have hInt4 : (-1586059829432869838199 : Int) * 1099511627776 ≤ (-72862473959 : Int) * 23934010609881479352796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12940633297821510376060 rfl
  have hBridge5 : (rup q11EdgeS002G037082P08AtanRatio) = N3.frac (-72862473959) 1099511627776 := root129_rup_cert (-72862473959 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P08AtanUp = N3.frac (-72862473959) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72862473959 : Int) * 1099511627776 = (-72862473959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P08AtanRatio) = q11EdgeS002G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P08AtanH0 : Rat := ((184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673 : Rat) / (77 * 2 ^ 370))
def q11EdgeS002G037082P08AtanH1 : Rat := ((9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877 : Rat) / (231 * 2 ^ 296))
def q11EdgeS002G037082P08AtanH2 : Rat := ((517356605445855329749396855920021183582026075337897448893301804848533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G037082P08AtanH3 : Rat := ((3911573429450815633713368600915698159438788791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G037082P08AtanH4 : Rat := ((207037555543074622172399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P08AtanP1 : Rat := ((82952189243307470025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G037082P08AtanP2 : Rat := ((6881065700257495536449794419966273500625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G037082P08AtanP3 : Rat := ((570799464163391805011695965752517343802892969389269006265625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G037082P08AtanP4 : Rat := ((47349065171260177407601864261854206890659596539164857837551120501760091875390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G037082P08AtanP5 : Rat := ((3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G037082P08AtanP6 : Rat := ((325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G037082P08AtanH6_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 6 0 = q11EdgeS002G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P08AtanH5_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 5 1 = q11EdgeS002G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-82952189243307470025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH6)) = q11EdgeS002G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 5 0 q11EdgeS002G037082P08AtanH6 q11EdgeS002G037082P08AtanH5 q11EdgeS002G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06064229315d9bfd : q11EdgeS002G037082P08AtanH4 = N3.frac (207037555543074622172399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanH4_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 4 2 = q11EdgeS002G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH4 = N3.frac (207037555543074622172399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_06064229315d9bfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82952189243307470025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-82952189243307470025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH5) = N3.frac (-82952189243307470025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-82952189243307470025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207037555543074622172399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH5)) = N3.frac (207037555543074622172399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207037555543074622172399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207037555543074622172399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH5)) = q11EdgeS002G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 4 1 q11EdgeS002G037082P08AtanH5 q11EdgeS002G037082P08AtanH4 q11EdgeS002G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b359200e1381917b : q11EdgeS002G037082P08AtanH3 = N3.frac (3911573429450815633713368600915698159438788791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanH3_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 3 3 = q11EdgeS002G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH3 = N3.frac (3911573429450815633713368600915698159438788791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b359200e1381917b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH4 = N3.frac (207037555543074622172399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_06064229315d9bfd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82952189243307470025 : Int) * (207037555543074622172399 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1908246498653434170988259295773352230537775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH4) = N3.frac (-1908246498653434170988259295773352230537775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1908246498653434170988259295773352230537775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3911573429450815633713368600915698159438788791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH4)) = N3.frac (3911573429450815633713368600915698159438788791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3911573429450815633713368600915698159438788791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3911573429450815633713368600915698159438788791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH4)) = q11EdgeS002G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 3 2 q11EdgeS002G037082P08AtanH4 q11EdgeS002G037082P08AtanH3 q11EdgeS002G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03ff7b9a664392eb : q11EdgeS002G037082P08AtanH2 = N3.frac (517356605445855329749396855920021183582026075337897448893301804848533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanH2_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 2 4 = q11EdgeS002G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH2 = N3.frac (517356605445855329749396855920021183582026075337897448893301804848533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_03ff7b9a664392eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH3 = N3.frac (3911573429450815633713368600915698159438788791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b359200e1381917b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82952189243307470025 : Int) * (3911573429450815633713368600915698159438788791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-324473579358897259588636901021341377097790959201714273588538489775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH3) = N3.frac (-324473579358897259588636901021341377097790959201714273588538489775) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-324473579358897259588636901021341377097790959201714273588538489775 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517356605445855329749396855920021183582026075337897448893301804848533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH3)) = N3.frac (517356605445855329749396855920021183582026075337897448893301804848533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517356605445855329749396855920021183582026075337897448893301804848533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517356605445855329749396855920021183582026075337897448893301804848533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH3)) = q11EdgeS002G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 2 3 q11EdgeS002G037082P08AtanH3 q11EdgeS002G037082P08AtanH2 q11EdgeS002G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_010ee2e70fe15e1c : q11EdgeS002G037082P08AtanH1 = N3.frac (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanH1_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 1 5 = q11EdgeS002G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH1 = N3.frac (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_010ee2e70fe15e1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH2 = N3.frac (517356605445855329749396855920021183582026075337897448893301804848533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_03ff7b9a664392eb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82952189243307470025 : Int) * (517356605445855329749396855920021183582026075337897448893301804848533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-8583172608243949470356497606354246477617944385221267899451777488593524819039968512544665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH2) = N3.frac (-8583172608243949470356497606354246477617944385221267899451777488593524819039968512544665) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-8583172608243949470356497606354246477617944385221267899451777488593524819039968512544665 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH2)) = N3.frac (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH2)) = q11EdgeS002G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 1 4 q11EdgeS002G037082P08AtanH2 q11EdgeS002G037082P08AtanH1 q11EdgeS002G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c07daa5eaf581ae5 : q11EdgeS002G037082P08AtanH0 = N3.frac (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanH0_exact : hsum (-q11EdgeS002G037082P08AtanDown ^ 2) 0 6 = q11EdgeS002G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge8 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (-82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P08AtanH0 = N3.frac (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c07daa5eaf581ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P08AtanH1 = N3.frac (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_010ee2e70fe15e1c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82952189243307470025 : Int) * (9777486118284982441755825382651069660627337811361654402488070580052179430653937992969965877 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-270354626269262543338229229615941881399678023727397073527099111323201178689882622582293288375067795447816778975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH1) = N3.frac (-270354626269262543338229229615941881399678023727397073527099111323201178689882622582293288375067795447816778975) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-270354626269262543338229229615941881399678023727397073527099111323201178689882622582293288375067795447816778975 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH1)) = N3.frac (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P08AtanDown ^ 2)) * q11EdgeS002G037082P08AtanH1)) = q11EdgeS002G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P08AtanDown ^ 2) 0 5 q11EdgeS002G037082P08AtanH1 q11EdgeS002G037082P08AtanH0 q11EdgeS002G037082P08AtanH1_exact hBridge33
theorem q11EdgeS002G037082P08AtanP0_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c6411840593306b : q11EdgeS002G037082P08AtanP1 = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP1_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP1 = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c6411840593306b
  have hBridge2 : q11EdgeS002G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP0 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82952189243307470025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (82952189243307470025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP0 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 0 q11EdgeS002G037082P08AtanP0 q11EdgeS002G037082P08AtanP1 q11EdgeS002G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0c8b74ebee8f183 : q11EdgeS002G037082P08AtanP2 = N3.frac (6881065700257495536449794419966273500625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP2_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP2 = N3.frac (6881065700257495536449794419966273500625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c0c8b74ebee8f183
  have hBridge2 : q11EdgeS002G037082P08AtanP1 = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c6411840593306b
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82952189243307470025 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6881065700257495536449794419966273500625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP1 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (6881065700257495536449794419966273500625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6881065700257495536449794419966273500625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6881065700257495536449794419966273500625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP1 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 1 q11EdgeS002G037082P08AtanP1 q11EdgeS002G037082P08AtanP2 q11EdgeS002G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8df68d22a3d9f39a : q11EdgeS002G037082P08AtanP3 = N3.frac (570799464163391805011695965752517343802892969389269006265625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP3_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP3 = N3.frac (570799464163391805011695965752517343802892969389269006265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8df68d22a3d9f39a
  have hBridge2 : q11EdgeS002G037082P08AtanP2 = N3.frac (6881065700257495536449794419966273500625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c0c8b74ebee8f183
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6881065700257495536449794419966273500625 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (570799464163391805011695965752517343802892969389269006265625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP2 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (570799464163391805011695965752517343802892969389269006265625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570799464163391805011695965752517343802892969389269006265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (570799464163391805011695965752517343802892969389269006265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP2 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 2 q11EdgeS002G037082P08AtanP2 q11EdgeS002G037082P08AtanP3 q11EdgeS002G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77db154d1a8abb60 : q11EdgeS002G037082P08AtanP4 = N3.frac (47349065171260177407601864261854206890659596539164857837551120501760091875390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP4_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP4 = N3.frac (47349065171260177407601864261854206890659596539164857837551120501760091875390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_77db154d1a8abb60
  have hBridge2 : q11EdgeS002G037082P08AtanP3 = N3.frac (570799464163391805011695965752517343802892969389269006265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8df68d22a3d9f39a
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570799464163391805011695965752517343802892969389269006265625 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (47349065171260177407601864261854206890659596539164857837551120501760091875390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP3 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (47349065171260177407601864261854206890659596539164857837551120501760091875390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47349065171260177407601864261854206890659596539164857837551120501760091875390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (47349065171260177407601864261854206890659596539164857837551120501760091875390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP3 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 3 q11EdgeS002G037082P08AtanP3 q11EdgeS002G037082P08AtanP4 q11EdgeS002G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_164827dd0f024e7e : q11EdgeS002G037082P08AtanP5 = N3.frac (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP5_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP5 = N3.frac (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_164827dd0f024e7e
  have hBridge2 : q11EdgeS002G037082P08AtanP4 = N3.frac (47349065171260177407601864261854206890659596539164857837551120501760091875390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_77db154d1a8abb60
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47349065171260177407601864261854206890659596539164857837551120501760091875390625 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP4 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP4 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 4 q11EdgeS002G037082P08AtanP4 q11EdgeS002G037082P08AtanP5 q11EdgeS002G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4db1249e4cdc4d83 : q11EdgeS002G037082P08AtanP6 = N3.frac (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanP6_exact : (q11EdgeS002G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P08AtanP6 = N3.frac (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4db1249e4cdc4d83
  have hBridge2 : q11EdgeS002G037082P08AtanP5 = N3.frac (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_164827dd0f024e7e
  have hBridge3 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9107809245 : Int) * (-9107809245 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (82952189243307470025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P08AtanDown ^ 2) = (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanDown) := pow_two q11EdgeS002G037082P08AtanDown
  have hBridge10 : (q11EdgeS002G037082P08AtanDown ^ 2) = N3.frac (82952189243307470025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3927708614580072859357076987077948456464308380749857426930119231867133544791924087540975527353515625 : Int) * (82952189243307470025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P08AtanP5 * (q11EdgeS002G037082P08AtanDown ^ 2)) = N3.frac (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P08AtanP5 * (q11EdgeS002G037082P08AtanDown ^ 2)) = q11EdgeS002G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P08AtanDown ^ 2) 5 q11EdgeS002G037082P08AtanP5 q11EdgeS002G037082P08AtanP6 q11EdgeS002G037082P08AtanP5_exact hBridge19
def q11EdgeS002G037082P08AtanSeries : QI := ⟨((-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545 : Rat) / (1001 * 2 ^ 481)), ((-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G037082P08AtanShifted : QI := ⟨((532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747 : Rat) / (477313995361328125 * 2 ^ 481)), ((532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS002G037082P08AtanPositive : QI := ⟨((4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Rat) / (477313995361328125 * 2 ^ 481)), ((4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS002G037082P08AtanValue : QI := ⟨((765254017131 : Rat) / 549755813888), ((191313504283 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e78fbb1df89fe181 : q11EdgeS002G037082P08AtanSeries.lo = N3.frac (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01d3eaa5c3364f21 : q11EdgeS002G037082P08AtanSeries.hi = N3.frac (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanSeries_exact : atser q11EdgeS002G037082P08AtanRatio = q11EdgeS002G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P08AtanRatio q11EdgeS002G037082P08AtanDown q11EdgeS002G037082P08AtanUp q11EdgeS002G037082P08AtanH0 q11EdgeS002G037082P08AtanP6 q11EdgeS002G037082P08AtanSeries
    q11EdgeS002G037082P08AtanDown_exact q11EdgeS002G037082P08AtanUp_exact q11EdgeS002G037082P08AtanH0_exact q11EdgeS002G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08AtanDown = N3.frac (-9107809245) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G037082P08AtanUp = N3.frac (-72862473959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P08AtanH0 = N3.frac (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c07daa5eaf581ae5
  have hBridge7 : q11EdgeS002G037082P08AtanP6 = N3.frac (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4db1249e4cdc4d83
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9107809245 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9107809244 rfl
  have hBridge11 : q11EdgeS002G037082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-9107809245 : Int) * (184907530940281939809291536866029704053118139592595808092001379412048416033546763927643445336267174901214192208673 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (-1684102519768023394301598996368683665019603362858644634488575973961807227937943446640023482497306309355310581523358918581885 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) = N3.frac (-1684102519768023394301598996368683665019603362858644634488575973961807227937943446640023482497306309355310581523358918581885) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G037082P08AtanDown) = N3.frac (9107809245) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9107809245) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9107809245 : Int) * (325812028289215205472034023909978587897970836963930863833413163240200897473008272315484611980854877020277195508056640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) = N3.frac (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat)) = N3.frac (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1684102519768023394301598996368683665019603362858644634488575973961807227937943446640023482497306309355310581523358918581885 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) - (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat))) = N3.frac (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1684102519768023394301598996368683665019603362858644634488575973961807227937943446640023482497306309355310581523358918581885 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2967433803384715782192766071921854030609183905640477253162796548063795889661961880556448305654467811928618693710950743468017578125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-413553363239578816500828674141029915822106221050689560856617914648572709091789514006872832451882583344372893167512835711426578258702636959820326295 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) + (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat))) = N3.frac (-413553363239578816500828674141029915822106221050689560856617914648572709091789514006872832451882583344372893167512835711426578258702636959820326295) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-72862473959 : Int) * 137438953472 - (-9107809245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G037082P08AtanUp - q11EdgeS002G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-413553363239578816500828674141029915822106221050689560856617914648572709091789514006872832451882583344372893167512835711426578258702636959820326295 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) + (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P08AtanUp - q11EdgeS002G037082P08AtanDown)) = N3.frac (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G037082P08AtanSeries.lo = N3.frac (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e78fbb1df89fe181
  have hBridge53 : q11EdgeS002G037082P08AtanSeries.hi = N3.frac (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01d3eaa5c3364f21
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) - (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat))) = q11EdgeS002G037082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G037082P08AtanDown * q11EdgeS002G037082P08AtanH0) + (((-q11EdgeS002G037082P08AtanDown) * q11EdgeS002G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P08AtanUp - q11EdgeS002G037082P08AtanDown)) = q11EdgeS002G037082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_563c814f46e9553d : q11EdgeS002G037082P08AtanShifted.lo = N3.frac (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd02ec59c9945fcf : q11EdgeS002G037082P08AtanShifted.hi = N3.frac (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanShifted_exact : atanS q11EdgeS002G037082P08AtanReduced = q11EdgeS002G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P08AtanReduced q11EdgeS002G037082P08AtanRatio q11EdgeS002G037082P08AtanIndex q11EdgeS002G037082P08AtanSeries q11EdgeS002G037082P08AtanShifted
    q11EdgeS002G037082P08AtanIndex_exact q11EdgeS002G037082P08AtanRatio_exact q11EdgeS002G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082P08AtanSeries.lo = N3.frac (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e78fbb1df89fe181
  have hBridge9 : q11EdgeS002G037082P08AtanSeries.hi = N3.frac (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01d3eaa5c3364f21
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-413553363239579273485634395387260373508081297016210274670939383282069696162457915831439840394012189037411963955555872718705409745117131034527357545 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G037082P08AtanSeries.lo) = N3.frac (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-413553363233894710539735685879780906980732060590627099903117872630277617768509670824048525254620729893087914033713435054177574789081792145521550743 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G037082P08AtanSeries.hi) = N3.frac (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082P08AtanShifted.lo = N3.frac (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_563c814f46e9553d
  have hBridge21 : q11EdgeS002G037082P08AtanShifted.hi = N3.frac (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cd02ec59c9945fcf
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G037082P08AtanSeries.lo) = q11EdgeS002G037082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G037082P08AtanSeries.hi) = q11EdgeS002G037082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_908581c66414de1f : q11EdgeS002G037082P08AtanPositive.lo = N3.frac (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30082d999c7fc357 : q11EdgeS002G037082P08AtanPositive.hi = N3.frac (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P08AtanPositive_exact : atanP q11EdgeS002G037082P08AtanMagnitude = q11EdgeS002G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P08AtanMagnitude q11EdgeS002G037082P08AtanReduced q11EdgeS002G037082P08AtanShifted q11EdgeS002G037082P08AtanPositive
    q11EdgeS002G037082P08AtanReduced_exact q11EdgeS002G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08AtanMagnitude = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (5724829545232869838199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4690137116282869838198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P08AtanShifted.lo = N3.frac (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_563c814f46e9553d
  have hBridge24 : q11EdgeS002G037082P08AtanShifted.hi = N3.frac (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cd02ec59c9945fcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (532865397113957668748734973379271928306133370882611252633699465554691380029596736304524959350700429767263481102683601135890837130133797143655242714801967319245949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P08AtanShifted.hi) = N3.frac (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (532865397111247057902025631041213123116141824378745527757277109132733113350792191152942573533351090908045953923676710115568141403622103662649011170011761223375747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P08AtanShifted.lo) = N3.frac (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P08AtanPositive.lo = N3.frac (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_908581c66414de1f
  have hBridge46 : q11EdgeS002G037082P08AtanPositive.hi = N3.frac (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_30082d999c7fc357
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P08AtanShifted.hi) = q11EdgeS002G037082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P08AtanShifted.lo) = q11EdgeS002G037082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P08AtanValue_exact : atanI q11EdgeS002G037082P08AtanArgument = q11EdgeS002G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P08AtanArgument q11EdgeS002G037082P08AtanMagnitude q11EdgeS002G037082P08AtanPositive q11EdgeS002G037082P08AtanValue
    q11EdgeS002G037082P08AtanMagnitude_exact q11EdgeS002G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08AtanArgument = N3.frac (5724829545232869838199) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (5724829545232869838199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5724829545232869838199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P08AtanPositive.lo = N3.frac (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_908581c66414de1f
  have hBridge10 : q11EdgeS002G037082P08AtanPositive.hi = N3.frac (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_30082d999c7fc357
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1530508034262 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 869923933092322795535508563899754867243356649563779313866730231907321681606179123344437866234026173379230502181533512393831202437743708905554726325380391481901056 rfl
  have hInt13 : (4148278160596373064489410565050520458607155682763490680170770677082838690520625153001250352280071633055541995973532360710733450382101261621996162416614667314502531 : Int) * 1099511627776 < ((1530508034262 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2110184613037197833978211783526620972041870878824850715821166607792420741030411248493584756033272966722189669606232018686742283561332727701421273674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P08AtanPositive.lo) = N3.frac (1530508034262) 1099511627776 := root129_rdn_cert (1530508034262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1530508034264 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 870163547678792765807448846346675700725267913428764277409353569123339353654376094715239181893168055628348717810000510424926889439329025522573675450053384300658687 rfl
  have hInt17 : (4148278160599083675351020450119226866944715831004488284243619171146740107347869182351331450210603923773949636263875747431563246967551782758405261391400255593407613 : Int) * 1099511627776 ≤ (1530508034264 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2109944998450727863706271501079700138559959614959865752278543270576403068982214277122783440374131084473071453977765020655646596559747411084402324549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS002G037082P08AtanPositive.hi) = N3.frac (1530508034264) 1099511627776 := root129_rup_cert (1530508034264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P08AtanValue.lo = N3.frac (765254017131) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082P08AtanValue.hi = N3.frac (191313504283) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1530508034262 : Int) * 549755813888 = (765254017131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P08AtanPositive.lo) = q11EdgeS002G037082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1530508034264 : Int) * 137438953472 = (191313504283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P08AtanPositive.hi) = q11EdgeS002G037082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P08 : EV := ⟨⟨((-188898427245 : Rat) / 274877906944), ((-755593708953 : Rat) / 1099511627776)⟩, ⟨((9848458997 : Rat) / 68719476736), ((157575343975 : Rat) / 1099511627776)⟩, ⟨((765254017131 : Rat) / 549755813888), ((191313504283 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G037082P08AtU_exact : edge q11EdgeS002G037082P08U q11EdgeS002G037082Y = q11EdgeS002G037082P08 := by
  refine q11Edge082_exact q11EdgeS002G037082P08U q11EdgeS002G037082Y q11EdgeS002G037082P08LogArgument q11EdgeS002G037082P08AtanArgument q11EdgeS002G037082P08LogValue q11EdgeS002G037082P08AtanValue q11EdgeS002G037082P08
    q11EdgeS002G037082P08LogArgument_exact q11EdgeS002G037082P08AtanArgument_exact q11EdgeS002G037082P08LogValue_exact q11EdgeS002G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P08U = N3.frac (5724829545232869838199) (5040830206232774005000) := rfl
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
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (5724829545232869838199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5724829545232869838199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P08LogValue.lo = N3.frac (9848458997) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G037082P08LogValue.hi = N3.frac (157575343975) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (9848458997 : Int) * (68719476736 : Int) = (9848458997 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) = N3.frac (9848458997) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157575343975 : Int) * (1099511627776 : Int) = (157575343975 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) = N3.frac (157575343975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P08AtanValue.lo = N3.frac (765254017131) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082P08AtanValue.hi = N3.frac (191313504283) (137438953472) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((9848458997 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-58871017739 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-58871017739) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5724829545232869838199 : Int) * (-58871017739 : Int) * (346403214087339195437343047680000 : Int) = (-337026541710155583130491388812061 : Int) * 5040830206232774005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (-337026541710155583130491388812061) (346403214087339195437343047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (765254017131 : Int) * (4330040176091739942966788096 : Int) = (1237191465232842656785078125 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.lo) = N3.frac (1237191465232842656785078125) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-337026541710155583130491388812061 : Int) * 4330040176091739942966788096 + (1237191465232842656785078125 : Int) * 346403214087339195437343047680000) * (346403214087339195437343047680000 : Int) = (-238051224491528170587685138812061 : Int) * 346403214087339195437343047680000 * 4330040176091739942966788096 := rfl
  have hBridge57 : ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.lo)) = N3.frac (-238051224491528170587685138812061) (346403214087339195437343047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157575343975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941936283801 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941936283801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5724829545232869838199 : Int) * (-941936283801 : Int) * (5542451425397427126997488762880000 : Int) = (-5392424667230818250547506214714399 : Int) * 5040830206232774005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5392424667230818250547506214714399) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082510044022934985741697024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (191313504283 : Int) * (1082510044022934985741697024 : Int) = (309297866308614840926328125 : Int) * 1008166041246554801 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.hi) = N3.frac (309297866308614840926328125) (1082510044022934985741697024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082510044022934985741697024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5392424667230818250547506214714399 : Int) * 1082510044022934985741697024 + (309297866308614840926328125 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-3808819591730710265004706214714399 : Int) * 5542451425397427126997488762880000 * 1082510044022934985741697024 := rfl
  have hBridge77 : ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.hi)) = N3.frac (-3808819591730710265004706214714399) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346403214087339195437343047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-755593708980 : Int) * 346403214087339195437343047680000 ≤ (-238051224491528170587685138812061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95471575206033078134479114993664 rfl
  have hInt80 : (-238051224491528170587685138812061 : Int) * 1099511627776 < ((-755593708980 : Int)+1) * 346403214087339195437343047680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250931638881306117302863932686335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.lo))) = N3.frac (-755593708980) 1099511627776 := root129_rdn_cert (-755593708980 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-755593708953 : Int)-1) * 5542451425397427126997488762880000 < (-3808819591730710265004706214714399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4473003853008061747144031391973375 rfl
  have hInt84 : (-3808819591730710265004706214714399 : Int) * 1099511627776 ≤ (-755593708953 : Int) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1069447572389365379853457370906624 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.hi))) = N3.frac (-755593708953) 1099511627776 := root129_rup_cert (-755593708953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P08.g.lo = N3.frac (-188898427245) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-755593708980 : Int) * 274877906944 = (-188898427245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.lo))) = q11EdgeS002G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P08.g.hi = N3.frac (-755593708953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-755593708953 : Int) * 1099511627776 = (-755593708953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P08AtanValue.hi))) = q11EdgeS002G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P08.l.lo = N3.frac (9848458997) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9848458997 : Int) * 68719476736 = (9848458997 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.lo) = q11EdgeS002G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P08.l.hi = N3.frac (157575343975) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157575343975 : Int) * 1099511627776 = (157575343975 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P08LogValue.hi) = q11EdgeS002G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P08.a.lo = N3.frac (765254017131) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (765254017131 : Int) * 549755813888 = (765254017131 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082P08AtanValue.lo = q11EdgeS002G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P08.a.hi = N3.frac (191313504283) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191313504283 : Int) * 137438953472 = (191313504283 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G037082P08AtanValue.hi = q11EdgeS002G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P08_exact : edge (q11EdgeS002G037082X - pinnedEdge 8) q11EdgeS002G037082Y = q11EdgeS002G037082P08 := by
  rw [q11EdgeS002G037082P08U_exact]
  exact q11EdgeS002G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
