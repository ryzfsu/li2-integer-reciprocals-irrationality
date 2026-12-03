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
def q11EdgeS002G037082P01U : Rat := ((5067777987843273546287 : Rat) / 2520415103116387002500)
def q11EdgeS002G037082P01LogArgument : Rat := ((25950020839700431099022103642405453131486369 : Rat) / 6352492292017187726801343449350935006250000)
def q11EdgeS002G037082P01AtanArgument : Rat := ((5067777987843273546287 : Rat) / 517346214475000000000)
theorem q11EdgeS002G037082P01U_exact : q11EdgeS002G037082X - pinnedEdge 1 = q11EdgeS002G037082P01U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (12 : Int) * 5040830206232774005000) * (2520415103116387002500 : Int) = (5067777987843273546287 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 1) = N3.frac (5067777987843273546287) (2520415103116387002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P01U = N3.frac (5067777987843273546287) (2520415103116387002500) := rfl
  have hInt9 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5067777987843273546287 : Int) * 2520415103116387002500 = (5067777987843273546287 : Int) * 2520415103116387002500 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 1) = q11EdgeS002G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P01LogArgument_exact : q11EdgeS002G037082P01U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P01LogArgument := by
  have hBridge1 : q11EdgeS002G037082P01U = N3.frac (5067777987843273546287) (2520415103116387002500) := rfl
  have hInt2 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067777987843273546287 : Int) * (5067777987843273546287 : Int) * (6352492292017187726801343449350935006250000 : Int) = (25682373734068818399496478642405453131486369 : Int) * 2520415103116387002500 * 2520415103116387002500 := rfl
  have hBridge6 : (q11EdgeS002G037082P01U * q11EdgeS002G037082P01U) = N3.frac (25682373734068818399496478642405453131486369) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01U ^ 2) = (q11EdgeS002G037082P01U * q11EdgeS002G037082P01U) := pow_two q11EdgeS002G037082P01U
  have hBridge8 : (q11EdgeS002G037082P01U ^ 2) = N3.frac (25682373734068818399496478642405453131486369) (6352492292017187726801343449350935006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25682373734068818399496478642405453131486369 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 6352492292017187726801343449350935006250000) * (6352492292017187726801343449350935006250000 : Int) = (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P01U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P01LogArgument = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := rfl
  have hInt23 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 = (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P01U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P01AtanArgument_exact : q11EdgeS002G037082P01U / q11EdgeS002G037082Y = q11EdgeS002G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P01U = N3.frac (5067777987843273546287) (2520415103116387002500) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067777987843273546287 : Int) * 1008166041246554801 * (517346214475000000000 : Int) = (5067777987843273546287 : Int) * 2520415103116387002500 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P01U / q11EdgeS002G037082Y) = N3.frac (5067777987843273546287) (517346214475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P01AtanArgument = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hInt10 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5067777987843273546287 : Int) * 517346214475000000000 = (5067777987843273546287 : Int) * 517346214475000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P01U / q11EdgeS002G037082Y) = q11EdgeS002G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P01LogK : Int := 2
def q11EdgeS002G037082P01LogDown : Rat := ((1122880136751 : Rat) / 1099511627776)
def q11EdgeS002G037082P01LogUp : Rat := ((70180008547 : Rat) / 68719476736)
def q11EdgeS002G037082P01LogY : Rat := ((23368508975 : Rat) / 2222391764527)
theorem q11EdgeS002G037082P01LogK_exact : logRed q11EdgeS002G037082P01LogArgument = q11EdgeS002G037082P01LogK := by
  have hBridge1 : q11EdgeS002G037082P01LogArgument = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := rfl
  have hInt2 : (6352492292017187726801343449350935006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1990942201169933380178304222905607583926271 : Int) * 25950020839700431099022103642405453131486369 + (8133027044507121612579002018086418016467382 : Int) * 6352492292017187726801343449350935006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P01LogArgument.num = (25950020839700431099022103642405453131486369 : Int) ∧ q11EdgeS002G037082P01LogArgument.den = (6352492292017187726801343449350935006250000 : Nat) := N3.canonical hInt2 (-1990942201169933380178304222905607583926271) (8133027044507121612579002018086418016467382) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25950020839700431099022103642405453131486369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25950020839700431099022103642405453131486369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25950020839700431099022103642405453131486369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6352492292017187726801343449350935006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6352492292017187726801343449350935006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6352492292017187726801343449350935006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25950020839700431099022103642405453131486369 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P01LogArgument / pow2z (2 : Int)) = N3.frac (25950020839700431099022103642405453131486369) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (25950020839700431099022103642405453131486369 : Int) * 3 ≤ (4 : Int) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23789814153173710331755184262398600705540893 rfl
  have hBridge42 : (q11EdgeS002G037082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt45 : (2 : Int) * 25409969168068750907205373797403740025000000 ≤ (25950020839700431099022103642405453131486369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27030124182963791482655563332408879344459107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25950020839700431099022103642405453131486369 : Int) - (Nat.log2 6352492292017187726801343449350935006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G037082P01LogDown_exact : rdn (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK) = q11EdgeS002G037082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogArgument = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := rfl
  have hInt10 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25950020839700431099022103642405453131486369 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK) = N3.frac (25950020839700431099022103642405453131486369) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25409969168068750907205373797403740025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122880136751 : Int) * 25409969168068750907205373797403740025000000 ≤ (25950020839700431099022103642405453131486369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410640642200376794214624748601978770785344 rfl
  have hInt18 : (25950020839700431099022103642405453131486369 : Int) * 1099511627776 < ((1122880136751 : Int)+1) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24999328525868374112990749048801761254214655 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK)) = N3.frac (1122880136751) 1099511627776 := root129_rdn_cert (1122880136751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P01LogDown = N3.frac (1122880136751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122880136751 : Int) * 1099511627776 = (1122880136751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK)) = q11EdgeS002G037082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P01LogUp_exact : rup (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK) = q11EdgeS002G037082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogArgument = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := rfl
  have hInt10 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25950020839700431099022103642405453131486369 : Int) * 1 * (25409969168068750907205373797403740025000000 : Int) = (25950020839700431099022103642405453131486369 : Int) * 6352492292017187726801343449350935006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK) = N3.frac (25950020839700431099022103642405453131486369) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25409969168068750907205373797403740025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122880136752 : Int)-1) * 25409969168068750907205373797403740025000000 < (25950020839700431099022103642405453131486369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410640642200376794214624748601978770785343 rfl
  have hInt18 : (25950020839700431099022103642405453131486369 : Int) * 1099511627776 ≤ (1122880136752 : Int) * 25409969168068750907205373797403740025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24999328525868374112990749048801761254214656 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK)) = N3.frac (1122880136752) 1099511627776 := root129_rup_cert (1122880136752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P01LogUp = N3.frac (70180008547) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122880136752 : Int) * 68719476736 = (70180008547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P01LogArgument / pow2z q11EdgeS002G037082P01LogK)) = q11EdgeS002G037082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P01LogY_exact : logCoordinate q11EdgeS002G037082P01LogDown = q11EdgeS002G037082P01LogY := by
  have hBridge1 : q11EdgeS002G037082P01LogDown = N3.frac (1122880136751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1122880136751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (23368508975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P01LogDown - (1 : Rat)) = N3.frac (23368508975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1122880136751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2222391764527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P01LogDown + (1 : Rat)) = N3.frac (2222391764527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23368508975 : Int) * 1099511627776 * (2222391764527 : Int) = (23368508975 : Int) * 1099511627776 * (2222391764527 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P01LogDown - (1 : Rat)) / (q11EdgeS002G037082P01LogDown + (1 : Rat))) = N3.frac (23368508975) (2222391764527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P01LogDown = ((q11EdgeS002G037082P01LogDown - (1 : Rat)) / (q11EdgeS002G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P01LogDown = N3.frac (23368508975) (2222391764527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt23 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23368508975 : Int) * 2222391764527 = (23368508975 : Int) * 2222391764527 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P01LogDown = q11EdgeS002G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P01LogH0 : Rat := ((290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876 : Rat) / 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251)
def q11EdgeS002G037082P01LogH1 : Rat := ((19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873 : Rat) / 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619)
def q11EdgeS002G037082P01LogH2 : Rat := ((11928702544041208689508043299977033363369543630688785643423749375896721797536 : Rat) / 59638802307118889524920806388306546790917804985648198366533332382402541847055)
def q11EdgeS002G037082P01LogH3 : Rat := ((2415210677177083015521240359032945399279868313866159 : Rat) / 16905020851090126952143575388875898376951882895290613)
def q11EdgeS002G037082P01LogH4 : Rat := ((54334191490317190670826644 : Rat) / 488963490348705828937839171)
def q11EdgeS002G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P01LogP1 : Rat := ((546087211714655550625 : Rat) / 4939025155037432615533729)
def q11EdgeS002G037082P01LogP2 : Rat := ((298211242798287034443683669789121937890625 : Rat) / 24393969482092535284478463764611685969627536645441)
def q11EdgeS002G037082P01LogP3 : Rat := ((162849346081678722141387538208535650788072245455366660400390625 : Rat) / 120482428903270483888728901794558680385692535324541814881885519964449579489)
def q11EdgeS002G037082P01LogP4 : Rat := ((88929945331298900665157561806754860152862596176121090318618674266505420074462890625 : Rat) / 595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481)
def q11EdgeS002G037082P01LogP5 : Rat := ((48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625 : Rat) / 2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649)
def q11EdgeS002G037082P01LogP6 : Rat := ((26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625 : Rat) / 14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121)
theorem q11EdgeS002G037082P01LogH6_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 6 0 = q11EdgeS002G037082P01LogH6 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P01LogH5_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 5 1 = q11EdgeS002G037082P01LogH5 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4939025155037432615533729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH6)) = q11EdgeS002G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 5 0 q11EdgeS002G037082P01LogH6 q11EdgeS002G037082P01LogH5 q11EdgeS002G037082P01LogH6_exact hBridge32
theorem q11EdgeS002G037082P01LogH4_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 4 2 = q11EdgeS002G037082P01LogH4 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH4 = N3.frac (54334191490317190670826644) (488963490348705828937839171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54329276705411758770871019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (1 : Int) * (54329276705411758770871019 : Int) = (546087211714655550625 : Int) * 4939025155037432615533729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH5) = N3.frac (546087211714655550625) (54329276705411758770871019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54329276705411758770871019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488963490348705828937839171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54329276705411758770871019 + (546087211714655550625 : Int) * 9) * (488963490348705828937839171 : Int) = (54334191490317190670826644 : Int) * 9 * 54329276705411758770871019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH5)) = N3.frac (54334191490317190670826644) (488963490348705828937839171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488963490348705828937839171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488963490348705828937839171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54334191490317190670826644 : Int) * 488963490348705828937839171 = (54334191490317190670826644 : Int) * 488963490348705828937839171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH5)) = q11EdgeS002G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 4 1 q11EdgeS002G037082P01LogH5 q11EdgeS002G037082P01LogH4 q11EdgeS002G037082P01LogH5_exact hBridge32
theorem q11EdgeS002G037082P01LogH3_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 3 3 = q11EdgeS002G037082P01LogH3 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH3 = N3.frac (2415210677177083015521240359032945399279868313866159) (16905020851090126952143575388875898376951882895290613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH4 = N3.frac (54334191490317190670826644) (488963490348705828937839171) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488963490348705828937839171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2415002978727160993163367912696556910993126127898659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (54334191490317190670826644 : Int) * (2415002978727160993163367912696556910993126127898659 : Int) = (29671207131717479696063762341212612391740852500 : Int) * 4939025155037432615533729 * 488963490348705828937839171 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH4) = N3.frac (29671207131717479696063762341212612391740852500) (2415002978727160993163367912696556910993126127898659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2415002978727160993163367912696556910993126127898659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16905020851090126952143575388875898376951882895290613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2415002978727160993163367912696556910993126127898659 + (29671207131717479696063762341212612391740852500 : Int) * 7) * (16905020851090126952143575388875898376951882895290613 : Int) = (2415210677177083015521240359032945399279868313866159 : Int) * 7 * 2415002978727160993163367912696556910993126127898659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH4)) = N3.frac (2415210677177083015521240359032945399279868313866159) (16905020851090126952143575388875898376951882895290613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16905020851090126952143575388875898376951882895290613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16905020851090126952143575388875898376951882895290613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2415210677177083015521240359032945399279868313866159 : Int) * 16905020851090126952143575388875898376951882895290613 = (2415210677177083015521240359032945399279868313866159 : Int) * 16905020851090126952143575388875898376951882895290613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH4)) = q11EdgeS002G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 3 2 q11EdgeS002G037082P01LogH4 q11EdgeS002G037082P01LogH3 q11EdgeS002G037082P01LogH4_exact hBridge32
theorem q11EdgeS002G037082P01LogH2_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 2 4 = q11EdgeS002G037082P01LogH2 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH2 = N3.frac (11928702544041208689508043299977033363369543630688785643423749375896721797536) (59638802307118889524920806388306546790917804985648198366533332382402541847055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH3 = N3.frac (2415210677177083015521240359032945399279868313866159) (16905020851090126952143575388875898376951882895290613) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16905020851090126952143575388875898376951882895290613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11927760461423777904984161277661309358183560997129639673306666476480508369411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (2415210677177083015521240359032945399279868313866159 : Int) * (11927760461423777904984161277661309358183560997129639673306666476480508369411 : Int) = (188416523486156904776404463144801037196526711829194023416579883242685625 : Int) * 4939025155037432615533729 * 16905020851090126952143575388875898376951882895290613 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH3) = N3.frac (188416523486156904776404463144801037196526711829194023416579883242685625) (11927760461423777904984161277661309358183560997129639673306666476480508369411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11927760461423777904984161277661309358183560997129639673306666476480508369411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59638802307118889524920806388306546790917804985648198366533332382402541847055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11927760461423777904984161277661309358183560997129639673306666476480508369411 + (188416523486156904776404463144801037196526711829194023416579883242685625 : Int) * 5) * (59638802307118889524920806388306546790917804985648198366533332382402541847055 : Int) = (11928702544041208689508043299977033363369543630688785643423749375896721797536 : Int) * 5 * 11927760461423777904984161277661309358183560997129639673306666476480508369411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH3)) = N3.frac (11928702544041208689508043299977033363369543630688785643423749375896721797536) (59638802307118889524920806388306546790917804985648198366533332382402541847055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59638802307118889524920806388306546790917804985648198366533332382402541847055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59638802307118889524920806388306546790917804985648198366533332382402541847055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11928702544041208689508043299977033363369543630688785643423749375896721797536 : Int) * 59638802307118889524920806388306546790917804985648198366533332382402541847055 = (11928702544041208689508043299977033363369543630688785643423749375896721797536 : Int) * 59638802307118889524920806388306546790917804985648198366533332382402541847055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH3)) = q11EdgeS002G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 2 3 q11EdgeS002G037082P01LogH3 q11EdgeS002G037082P01LogH2 q11EdgeS002G037082P01LogH3_exact hBridge32
theorem q11EdgeS002G037082P01LogH1_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 1 5 = q11EdgeS002G037082P01LogH1 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH1 = N3.frac (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873) (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH2 = N3.frac (11928702544041208689508043299977033363369543630688785643423749375896721797536) (59638802307118889524920806388306546790917804985648198366533332382402541847055) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59638802307118889524920806388306546790917804985648198366533332382402541847055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (11928702544041208689508043299977033363369543630688785643423749375896721797536 : Int) * (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) = (1302822382329796361435204127288519971673570494355701973947794307972005190178562546289305969652000 : Int) * 4939025155037432615533729 * 59638802307118889524920806388306546790917804985648198366533332382402541847055 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH2) = N3.frac (1302822382329796361435204127288519971673570494355701973947794307972005190178562546289305969652000) (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 + (1302822382329796361435204127288519971673570494355701973947794307972005190178562546289305969652000 : Int) * 3) * (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) = (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873 : Int) * 3 * 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH2)) = N3.frac (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873) (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873 : Int) * 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 = (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873 : Int) * 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH2)) = q11EdgeS002G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 1 4 q11EdgeS002G037082P01LogH2 q11EdgeS002G037082P01LogH1 q11EdgeS002G037082P01LogH2_exact hBridge32
theorem q11EdgeS002G037082P01LogH0_exact : hsum (q11EdgeS002G037082P01LogY ^ 2) 0 6 = q11EdgeS002G037082P01LogH0 := by
  have hBridge1 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt2 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge6 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge8 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P01LogH0 = N3.frac (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876) (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P01LogH1 = N3.frac (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873) (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619) := rfl
  have hInt19 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (546087211714655550625 : Int) * (19638472476459974282821722777602014099291476297316305189679324957957660798540430812655257636390439873 : Int) * (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) = (10724318677005033870336250073699154917803031170512231301484528845774614286566513786639261925885766781745610047924770070625 : Int) * 4939025155037432615533729 * 58911508962232933459380862720424176737959408180465848463116131490949066380050756750326904991262363619 := rfl
  have hBridge23 : ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH1) = N3.frac (10724318677005033870336250073699154917803031170512231301484528845774614286566513786639261925885766781745610047924770070625) (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 + (10724318677005033870336250073699154917803031170512231301484528845774614286566513786639261925885766781745610047924770070625 : Int) * 1) * (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) = (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876 : Int) * 1 * 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH1)) = N3.frac (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876) (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876 : Int) * 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 = (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876 : Int) * 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P01LogY ^ 2) * q11EdgeS002G037082P01LogH1)) = q11EdgeS002G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 0 5 q11EdgeS002G037082P01LogH1 q11EdgeS002G037082P01LogH0 q11EdgeS002G037082P01LogH1_exact hBridge32
theorem q11EdgeS002G037082P01LogP0_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P01LogP0 := by
  have hBridge1 : q11EdgeS002G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P01LogP1_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P01LogP1 := by
  have hBridge1 : q11EdgeS002G037082P01LogP1 = N3.frac (546087211714655550625) (4939025155037432615533729) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (546087211714655550625 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 1 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP0 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546087211714655550625 : Int) * 4939025155037432615533729 = (546087211714655550625 : Int) * 4939025155037432615533729 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP0 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 0 q11EdgeS002G037082P01LogP0 q11EdgeS002G037082P01LogP1 q11EdgeS002G037082P01LogP0_exact hBridge19
theorem q11EdgeS002G037082P01LogP2_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P01LogP2 := by
  have hBridge1 : q11EdgeS002G037082P01LogP2 = N3.frac (298211242798287034443683669789121937890625) (24393969482092535284478463764611685969627536645441) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP1 = N3.frac (546087211714655550625) (4939025155037432615533729) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24393969482092535284478463764611685969627536645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (546087211714655550625 : Int) * (546087211714655550625 : Int) * (24393969482092535284478463764611685969627536645441 : Int) = (298211242798287034443683669789121937890625 : Int) * 4939025155037432615533729 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP1 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (298211242798287034443683669789121937890625) (24393969482092535284478463764611685969627536645441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24393969482092535284478463764611685969627536645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24393969482092535284478463764611685969627536645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298211242798287034443683669789121937890625 : Int) * 24393969482092535284478463764611685969627536645441 = (298211242798287034443683669789121937890625 : Int) * 24393969482092535284478463764611685969627536645441 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP1 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 1 q11EdgeS002G037082P01LogP1 q11EdgeS002G037082P01LogP2 q11EdgeS002G037082P01LogP1_exact hBridge19
theorem q11EdgeS002G037082P01LogP3_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P01LogP3 := by
  have hBridge1 : q11EdgeS002G037082P01LogP3 = N3.frac (162849346081678722141387538208535650788072245455366660400390625) (120482428903270483888728901794558680385692535324541814881885519964449579489) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP2 = N3.frac (298211242798287034443683669789121937890625) (24393969482092535284478463764611685969627536645441) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (24393969482092535284478463764611685969627536645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120482428903270483888728901794558680385692535324541814881885519964449579489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298211242798287034443683669789121937890625 : Int) * (546087211714655550625 : Int) * (120482428903270483888728901794558680385692535324541814881885519964449579489 : Int) = (162849346081678722141387538208535650788072245455366660400390625 : Int) * 24393969482092535284478463764611685969627536645441 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP2 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (162849346081678722141387538208535650788072245455366660400390625) (120482428903270483888728901794558680385692535324541814881885519964449579489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120482428903270483888728901794558680385692535324541814881885519964449579489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120482428903270483888728901794558680385692535324541814881885519964449579489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162849346081678722141387538208535650788072245455366660400390625 : Int) * 120482428903270483888728901794558680385692535324541814881885519964449579489 = (162849346081678722141387538208535650788072245455366660400390625 : Int) * 120482428903270483888728901794558680385692535324541814881885519964449579489 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP2 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 2 q11EdgeS002G037082P01LogP2 q11EdgeS002G037082P01LogP3 q11EdgeS002G037082P01LogP2_exact hBridge19
theorem q11EdgeS002G037082P01LogP4_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P01LogP4 := by
  have hBridge1 : q11EdgeS002G037082P01LogP4 = N3.frac (88929945331298900665157561806754860152862596176121090318618674266505420074462890625) (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP3 = N3.frac (162849346081678722141387538208535650788072245455366660400390625) (120482428903270483888728901794558680385692535324541814881885519964449579489) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (120482428903270483888728901794558680385692535324541814881885519964449579489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162849346081678722141387538208535650788072245455366660400390625 : Int) * (546087211714655550625 : Int) * (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 : Int) = (88929945331298900665157561806754860152862596176121090318618674266505420074462890625 : Int) * 120482428903270483888728901794558680385692535324541814881885519964449579489 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP3 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (88929945331298900665157561806754860152862596176121090318618674266505420074462890625) (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88929945331298900665157561806754860152862596176121090318618674266505420074462890625 : Int) * 595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 = (88929945331298900665157561806754860152862596176121090318618674266505420074462890625 : Int) * 595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP3 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 3 q11EdgeS002G037082P01LogP3 q11EdgeS002G037082P01LogP4 q11EdgeS002G037082P01LogP3_exact hBridge19
theorem q11EdgeS002G037082P01LogP5_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P01LogP5 := by
  have hBridge1 : q11EdgeS002G037082P01LogP5 = N3.frac (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625) (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP4 = N3.frac (88929945331298900665157561806754860152862596176121090318618674266505420074462890625) (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88929945331298900665157561806754860152862596176121090318618674266505420074462890625 : Int) * (546087211714655550625 : Int) * (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 : Int) = (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625 : Int) * 595065747093261954135160229499234108464236446267331802657738701928778448283340977276029343346084481 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP4 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625) (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625 : Int) * 2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 = (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625 : Int) * 2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP4 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 4 q11EdgeS002G037082P01LogP4 q11EdgeS002G037082P01LogP5 q11EdgeS002G037082P01LogP4_exact hBridge19
theorem q11EdgeS002G037082P01LogP6_exact : (q11EdgeS002G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P01LogP6 := by
  have hBridge1 : q11EdgeS002G037082P01LogP6 = N3.frac (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625) (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121) := rfl
  have hBridge2 : q11EdgeS002G037082P01LogP5 = N3.frac (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625) (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649) := rfl
  have hBridge3 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hInt4 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge8 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge10 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge9.trans hBridge8
  have hInt11 : (2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48563505883905766719392501703926238626960633238976121350586410481041200912183801242266502475738525390625 : Int) * (546087211714655550625 : Int) * (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 : Int) = (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625 : Int) * 2939044693794763789806245933405919035291623633289564353696668976919243619793899594925225011444359774012854212529510138959649 * 4939025155037432615533729 := rfl
  have hBridge15 : (q11EdgeS002G037082P01LogP5 * (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625) (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625 : Int) * 14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 = (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625 : Int) * 14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 := rfl
  have hBridge19 : (q11EdgeS002G037082P01LogP5 * (q11EdgeS002G037082P01LogY ^ 2)) = q11EdgeS002G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01LogY ^ 2) 5 q11EdgeS002G037082P01LogP5 q11EdgeS002G037082P01LogP6 q11EdgeS002G037082P01LogP5_exact hBridge19
def q11EdgeS002G037082P01LogPositive : QI := ⟨((1547370410301 : Rat) / 1099511627776), ((1547370410303 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P01LogPositive_exact : logPos q11EdgeS002G037082P01LogArgument q11EdgeS002G037082P01LogK = q11EdgeS002G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P01LogArgument q11EdgeS002G037082P01LogK q11EdgeS002G037082P01LogDown q11EdgeS002G037082P01LogUp q11EdgeS002G037082P01LogY q11EdgeS002G037082P01LogH0 q11EdgeS002G037082P01LogP6 q11EdgeS002G037082P01LogPositive
    q11EdgeS002G037082P01LogDown_exact q11EdgeS002G037082P01LogUp_exact q11EdgeS002G037082P01LogY_exact q11EdgeS002G037082P01LogH0_exact q11EdgeS002G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01LogDown = N3.frac (1122880136751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P01LogUp = N3.frac (70180008547) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G037082P01LogY = N3.frac (23368508975) (2222391764527) := rfl
  have hBridge7 : q11EdgeS002G037082P01LogH0 = N3.frac (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876) (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251) := rfl
  have hBridge8 : q11EdgeS002G037082P01LogP6 = N3.frac (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625) (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1122880136751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122880136750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2222391764527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222391764526 rfl
  have hInt15 : (0 : Int) * 2222391764527 ≤ (23368508975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23368508975 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23368508975 : Int) * (290976149004358620224688683657259683648788542726837383247271713243850892973882626411383915394917503394054312650469428527075876 : Int) * (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) = (6799678749519291730839254020625608741252375808589270363779383675202555956021940595890997069076770347448551166809950878498093638811987100 : Int) * 2222391764527 * 290965424685681615190818347407185984493870739695666871015970228715005118359596059897597276132991617627272567040421503757005251 := rfl
  have hBridge21 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0) = N3.frac (6799678749519291730839254020625608741252375808589270363779383675202555956021940595890997069076770347448551166809950878498093638811987100) (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6799678749519291730839254020625608741252375808589270363779383675202555956021940595890997069076770347448551166809950878498093638811987100 : Int) * (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) = (13599357499038583461678508041251217482504751617178540727558767350405111912043881191781994138153540694897102333619901756996187277623974200 : Int) * 1 * 646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) = N3.frac (13599357499038583461678508041251217482504751617178540727558767350405111912043881191781994138153540694897102333619901756996187277623974200) (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32260273688601693253428719753611963870200394879684081097055498088443025040962962762964910725545667078575321778907984667199237764401215527241066958882145014534767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23368508975 : Int) * (26519909519230368972352773910270075572233058402602061921538443329123107631195878500975616403698172845610933363437652587890625 : Int) * (32260273688601693253428719753611963870200394879684081097055498088443025040962962762964910725545667078575321778907984667199237764401215527241066958882145014534767 : Int) = (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 2222391764527 * 14516015674431626895195446908542432552588659127369704262876157752853915771264957383773079076393325945261214982506263630762103936140030958508929501121 := rfl
  have hBridge31 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) = N3.frac (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375) (32260273688601693253428719753611963870200394879684081097055498088443025040962962762964910725545667078575321778907984667199237764401215527241066958882145014534767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2222391764527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23368508975 : Int) * (23368508975 : Int) * (4939025155037432615533729 : Int) = (546087211714655550625 : Int) * 2222391764527 * 2222391764527 := rfl
  have hBridge36 : (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) = N3.frac (546087211714655550625) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082P01LogY ^ 2) = (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogY) := pow_two q11EdgeS002G037082P01LogY
  have hBridge38 : (q11EdgeS002G037082P01LogY ^ 2) = N3.frac (546087211714655550625) (4939025155037432615533729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4939025155037432615533729 - (546087211714655550625 : Int) * 1) * (4939025155037432615533729 : Int) = (4938479067825717959983104 : Int) * 1 * 4939025155037432615533729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2)) = N3.frac (4938479067825717959983104) (4939025155037432615533729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32260273688601693253428719753611963870200394879684081097055498088443025040962962762964910725545667078575321778907984667199237764401215527241066958882145014534767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4939025155037432615533729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32256706805997381705420476797328878521084589697613980131241413803144369311213499201335876570205323315175966411679718727238871274147510917883655255227062279995392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4938479067825717959983104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 4939025155037432615533729 * (32256706805997381705420476797328878521084589697613980131241413803144369311213499201335876570205323315175966411679718727238871274147510917883655255227062279995392 : Int) = (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 32260273688601693253428719753611963870200394879684081097055498088443025040962962762964910725545667078575321778907984667199237764401215527241066958882145014534767 * (4938479067825717959983104 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))) = N3.frac (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375) (32256706805997381705420476797328878521084589697613980131241413803144369311213499201335876570205323315175966411679718727238871274147510917883655255227062279995392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32256706805997381705420476797328878521084589697613980131241413803144369311213499201335876570205323315175966411679718727238871274147510917883655255227062279995392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * (16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 : Int) = (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 1 * 32256706805997381705420476797328878521084589697613980131241413803144369311213499201335876570205323315175966411679718727238871274147510917883655255227062279995392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2)))) = N3.frac (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375) (16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G037082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G037082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70180008547 : Int) * 1099511627776 - (1122880136751 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122880136751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1122880136751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1122880136751 : Int) = (1 : Int) * 1099511627776 * (1122880136751 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) / q11EdgeS002G037082P01LogDown) = N3.frac (1) (1122880136751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13599357499038583461678508041251217482504751617178540727558767350405111912043881191781994138153540694897102333619901756996187277623974200 : Int) * 16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 - (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277) * (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) = (3731119019160041710112147349543679662399684772960313884882109029462630513594486391003582631995733195675673981356486103507219935442212150550814307698481356764475 : Int) * 646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 * 16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) = N3.frac (3731119019160041710112147349543679662399684772960313884882109029462630513594486391003582631995733195675673981356486103507219935442212150550814307698481356764475) (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3731119019160041710112147349543679662399684772960313884882109029462630513594486391003582631995733195675673981356486103507219935442212150550814307698481356764475 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) * (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Int) = (119054898339817411659908330065143501485072825658551122098044748286386810954852463650751271363521977179486663284299946383649899104015540329551565633030759741833327102824974961527 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogK : Rat) * L2.lo)) = N3.frac (119054898339817411659908330065143501485072825658551122098044748286386810954852463650751271363521977179486663284299946383649899104015540329551565633030759741833327102824974961527) (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13599357499038583461678508041251217482504751617178540727558767350405111912043881191781994138153540694897102333619901756996187277623974200 : Int) * 16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 + (619730743616322812422987323988292105683656486072905447366976858744142219559491876733058238185977975333760385661619721353054046630859375 : Int) * 646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277) * (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) = (3731119019160041710112160983620039221501558078681441627308434069905324117514328464494475003124563504496962108637726195022677278170696706184684074887507235670725 : Int) * 646639163583559889135646194903382155438997054208507800453158989790839988793019171258777993432828104217974357263343247868365659607094531277 * 16128353402998690852710238398664439260542294848806990065620706901572184655606749600667938285102661657587983205839859363619435637073755458941827627613531139997696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) = N3.frac (3731119019160041710112160983620039221501558078681441627308434069905324117514328464494475003124563504496962108637726195022677278170696706184684074887507235670725) (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122880136751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3731119019160041710112160983620039221501558078681441627308434069905324117514328464494475003124563504496962108637726195022677278170696706184684074887507235670725 : Int) * 1122880136751 + (1 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) * (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) = (3731119019318038883297821222530331764929077693964668983517693030568489946693496073794956360132633172605392301300816229927576367761711232533878839483569905437381 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 * 1122880136751 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) / q11EdgeS002G037082P01LogDown)) = N3.frac (3731119019318038883297821222530331764929077693964668983517693030568489946693496073794956360132633172605392301300816229927576367761711232533878839483569905437381) (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3731119019318038883297821222530331764929077693964668983517693030568489946693496073794956360132633172605392301300816229927576367761711232533878839483569905437381 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656) * (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Int) = (119054898339892750583143506937326644767624122925403964792502524588619368830744466345179697052532715775518049164873499794603083261791407785979469817277162085950313476634549892233 : Int) * 177411887432985599379812622385308831865965243336876890721827775917294031211674245607347321136129278233467815264238452999813792007811310048360103903748842539974656 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) / q11EdgeS002G037082P01LogDown)) + ((q11EdgeS002G037082P01LogK : Rat) * L2.hi)) = N3.frac (119054898339892750583143506937326644767624122925403964792502524588619368830744466345179697052532715775518049164873499794603083261791407785979469817277162085950313476634549892233) (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1547370410301 : Int) * 84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 ≤ (119054898339817411659908330065143501485072825658551122098044748286386810954852463650751271363521977179486663284299946383649899104015540329551565633030759741833327102824974961527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29203505470019092911836629600316601047757302048159409853897059701784020679036121024544195543393568837930434086768738238425824009454475699927800865326157184946347974994744573952 rfl
  have hInt114 : (119054898339817411659908330065143501485072825658551122098044748286386810954852463650751271363521977179486663284299946383649899104015540329551565633030759741833327102824974961527 : Int) * 1099511627776 < ((1547370410301 : Int)+1) * 84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55393074764978465386184983704445682213525257984149593366578983959950575197502272762528616125064071921283879069472894699870394866340559685375745994295292543053652025005255426047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogK : Rat) * L2.lo))) = N3.frac (1547370410301) 1099511627776 := root129_rdn_cert (1547370410301 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1547370410303 : Int)-1) * 84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 < (119054898339892750583143506937326644767624122925403964792502524588619368830744466345179697052532715775518049164873499794603083261791407785979469817277162085950313476634549892233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27442947356221965411171181681771073884303661651989842402418869066194295334073982486722932741433911213326968304139686346569239921129124323547511257594492695923694290191209463807 rfl
  have hInt118 : (119054898339892750583143506937326644767624122925403964792502524588619368830744466345179697052532715775518049164873499794603083261791407785979469817277162085950313476634549892233 : Int) * 1099511627776 ≤ (1547370410303 : Int) * 84596580234997558298021613304762283261282560032309003220476043661734595876538393787072811668457640759214313156241632938296218875795035385303546859621449728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57153632878775592886850431622991209376978898380319160818057174595540300542464411300349878927023729545887344852101946591726978954665911061756035602026957032076305709808790536192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) / q11EdgeS002G037082P01LogDown)) + ((q11EdgeS002G037082P01LogK : Rat) * L2.hi))) = N3.frac (1547370410303) 1099511627776 := root129_rup_cert (1547370410303 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082P01LogPositive.lo = N3.frac (1547370410301) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G037082P01LogPositive.hi = N3.frac (1547370410303) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1547370410301 : Int) * 1099511627776 = (1547370410301 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogK : Rat) * L2.lo))) = q11EdgeS002G037082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1547370410303 : Int) * 1099511627776 = (1547370410303 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P01LogY * q11EdgeS002G037082P01LogP6) / ((1 : Rat) - (q11EdgeS002G037082P01LogY ^ 2))))) + ((q11EdgeS002G037082P01LogUp - q11EdgeS002G037082P01LogDown) / q11EdgeS002G037082P01LogDown)) + ((q11EdgeS002G037082P01LogK : Rat) * L2.hi))) = q11EdgeS002G037082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082P01LogValue : QI := ⟨((1547370410301 : Rat) / 1099511627776), ((1547370410303 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P01LogValue_exact : logI q11EdgeS002G037082P01LogArgument = q11EdgeS002G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P01LogArgument q11EdgeS002G037082P01LogK q11EdgeS002G037082P01LogPositive q11EdgeS002G037082P01LogValue q11EdgeS002G037082P01LogK_exact q11EdgeS002G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01LogArgument = N3.frac (25950020839700431099022103642405453131486369) (6352492292017187726801343449350935006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6352492292017187726801343449350935006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6352492292017187726801343449350935006249999 rfl
  have hInt7 : (0 : Int) * 6352492292017187726801343449350935006250000 < (25950020839700431099022103642405453131486369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25950020839700431099022103642405453131486368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P01LogPositive.lo = N3.frac (1547370410301) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P01LogPositive.hi = N3.frac (1547370410303) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082P01LogValue.lo = N3.frac (1547370410301) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P01LogValue.hi = N3.frac (1547370410303) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1547370410301 : Int) * 1099511627776 = (1547370410301 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P01LogPositive.lo = q11EdgeS002G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547370410303 : Int) * 1099511627776 = (1547370410303 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082P01LogPositive.hi = q11EdgeS002G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P01AtanMagnitude : Rat := ((5067777987843273546287 : Rat) / 517346214475000000000)
def q11EdgeS002G037082P01AtanReduced : Rat := ((517346214475000000000 : Rat) / 5067777987843273546287)
def q11EdgeS002G037082P01AtanRatio : Rat := ((517346214475000000000 : Rat) / 5067777987843273546287)
def q11EdgeS002G037082P01AtanDown : Rat := ((112244099833 : Rat) / 1099511627776)
def q11EdgeS002G037082P01AtanUp : Rat := ((56122049917 : Rat) / 549755813888)
def q11EdgeS002G037082P01AtanIndex : Nat := 0
theorem q11EdgeS002G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P01AtanArgument = q11EdgeS002G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P01AtanArgument = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt5 : (0 : Int) * 517346214475000000000 ≤ (5067777987843273546287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067777987843273546287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P01AtanMagnitude = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hInt8 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067777987843273546287 : Int) * 517346214475000000000 = (5067777987843273546287 : Int) * 517346214475000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P01AtanArgument = q11EdgeS002G037082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P01AtanMagnitude = q11EdgeS002G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P01AtanMagnitude = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt5 : (1 : Int) * 517346214475000000000 < (5067777987843273546287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4550431773368273546286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 517346214475000000000 * (5067777987843273546287 : Int) = (517346214475000000000 : Int) * 1 * (5067777987843273546287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P01AtanMagnitude) = N3.frac (517346214475000000000) (5067777987843273546287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P01AtanReduced = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hInt14 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (517346214475000000000 : Int) * 5067777987843273546287 = (517346214475000000000 : Int) * 5067777987843273546287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P01AtanMagnitude) = q11EdgeS002G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P01AtanIndex_exact : atIdx q11EdgeS002G037082P01AtanReduced = q11EdgeS002G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P01AtanReduced = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5067777987843273546287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5067777987843273546286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (517346214475000000000 : Int) * 8 < (1 : Int) * 5067777987843273546287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929008272043273546286 rfl
  have hBridge13 : q11EdgeS002G037082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082P01AtanIndex]
theorem q11EdgeS002G037082P01AtanRatio_exact : (q11EdgeS002G037082P01AtanReduced - (q11EdgeS002G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P01AtanReduced * ((q11EdgeS002G037082P01AtanIndex : Rat) / 4)) = q11EdgeS002G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P01AtanReduced = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((517346214475000000000 : Int) * 1 - (0 : Int) * 5067777987843273546287) * (5067777987843273546287 : Int) = (517346214475000000000 : Int) * 5067777987843273546287 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082P01AtanReduced - ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (517346214475000000000) (5067777987843273546287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (517346214475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5067777987843273546287 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082P01AtanReduced * ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P01AtanReduced * ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (517346214475000000000 : Int) * 1 * (5067777987843273546287 : Int) = (517346214475000000000 : Int) * 5067777987843273546287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P01AtanReduced - ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P01AtanReduced * ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (517346214475000000000) (5067777987843273546287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P01AtanRatio = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hInt35 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5067777987843273546287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (517346214475000000000 : Int) * 5067777987843273546287 = (517346214475000000000 : Int) * 5067777987843273546287 := rfl
  have hBridge38 : ((q11EdgeS002G037082P01AtanReduced - ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P01AtanReduced * ((q11EdgeS002G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P01AtanDown_exact : rdn q11EdgeS002G037082P01AtanRatio = q11EdgeS002G037082P01AtanDown := by
  have hBridge1 : q11EdgeS002G037082P01AtanRatio = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hInt2 : 0 < (5067777987843273546287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112244099833 : Int) * 5067777987843273546287 ≤ (517346214475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2198606970634025529929 rfl
  have hInt4 : (517346214475000000000 : Int) * 1099511627776 < ((112244099833 : Int)+1) * 5067777987843273546287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2869171017209248016357 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P01AtanRatio) = N3.frac (112244099833) 1099511627776 := root129_rdn_cert (112244099833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112244099833 : Int) * 1099511627776 = (112244099833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P01AtanRatio) = q11EdgeS002G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P01AtanUp_exact : rup q11EdgeS002G037082P01AtanRatio = q11EdgeS002G037082P01AtanUp := by
  have hBridge1 : q11EdgeS002G037082P01AtanRatio = N3.frac (517346214475000000000) (5067777987843273546287) := rfl
  have hInt2 : 0 < (5067777987843273546287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112244099834 : Int)-1) * 5067777987843273546287 < (517346214475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2198606970634025529928 rfl
  have hInt4 : (517346214475000000000 : Int) * 1099511627776 ≤ (112244099834 : Int) * 5067777987843273546287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2869171017209248016358 rfl
  have hBridge5 : (rup q11EdgeS002G037082P01AtanRatio) = N3.frac (112244099834) 1099511627776 := root129_rup_cert (112244099834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P01AtanUp = N3.frac (56122049917) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112244099834 : Int) * 549755813888 = (56122049917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P01AtanRatio) = q11EdgeS002G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P01AtanH0 : Rat := ((8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G037082P01AtanH1 : Rat := ((2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G037082P01AtanH2 : Rat := ((1215383791161270081983415363587039446872493452700225677699821275549627825813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G037082P01AtanH3 : Rat := ((143525879623096176365039384944886151923156238353119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082P01AtanH4 : Rat := ((13184795374235036686116935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P01AtanP1 : Rat := ((12598737947320470627889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P01AtanP2 : Rat := ((158728197865252825730070823031105569904596321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P01AtanP3 : Rat := ((1999774969754752893507988259596958596405316243264464151817949396369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P01AtanP4 : Rat := ((25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P01AtanP5 : Rat := ((317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P01AtanP6 : Rat := ((3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P01AtanH6_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 6 0 = q11EdgeS002G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P01AtanH5_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 5 1 = q11EdgeS002G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12598737947320470627889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH6)) = q11EdgeS002G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 5 0 q11EdgeS002G037082P01AtanH6 q11EdgeS002G037082P01AtanH5 q11EdgeS002G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25ec436b1a77e2dc : q11EdgeS002G037082P01AtanH4 = N3.frac (13184795374235036686116935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanH4_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 4 2 = q11EdgeS002G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH4 = N3.frac (13184795374235036686116935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25ec436b1a77e2dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12598737947320470627889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12598737947320470627889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH5) = N3.frac (-12598737947320470627889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12598737947320470627889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13184795374235036686116935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH5)) = N3.frac (13184795374235036686116935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13184795374235036686116935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13184795374235036686116935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH5)) = q11EdgeS002G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 4 1 q11EdgeS002G037082P01AtanH5 q11EdgeS002G037082P01AtanH4 q11EdgeS002G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a2c193488e5a6513 : q11EdgeS002G037082P01AtanH3 = N3.frac (143525879623096176365039384944886151923156238353119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanH3_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 3 3 = q11EdgeS002G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH3 = N3.frac (143525879623096176365039384944886151923156238353119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2c193488e5a6513
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH4 = N3.frac (13184795374235036686116935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25ec436b1a77e2dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12598737947320470627889 : Int) * (13184795374235036686116935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-166111781809030362446487642003695288968726200215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH4) = N3.frac (-166111781809030362446487642003695288968726200215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-166111781809030362446487642003695288968726200215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143525879623096176365039384944886151923156238353119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH4)) = N3.frac (143525879623096176365039384944886151923156238353119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143525879623096176365039384944886151923156238353119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143525879623096176365039384944886151923156238353119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH4)) = q11EdgeS002G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 3 2 q11EdgeS002G037082P01AtanH4 q11EdgeS002G037082P01AtanH3 q11EdgeS002G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1eed149a9c05f389 : q11EdgeS002G037082P01AtanH2 = N3.frac (1215383791161270081983415363587039446872493452700225677699821275549627825813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanH2_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 2 4 = q11EdgeS002G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH2 = N3.frac (1215383791161270081983415363587039446872493452700225677699821275549627825813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eed149a9c05f389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH3 = N3.frac (143525879623096176365039384944886151923156238353119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2c193488e5a6513
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12598737947320470627889 : Int) * (143525879623096176365039384944886151923156238353119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1808244946030051683561960885560616919190577566915652055690364389231535791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH3) = N3.frac (-1808244946030051683561960885560616919190577566915652055690364389231535791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1808244946030051683561960885560616919190577566915652055690364389231535791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215383791161270081983415363587039446872493452700225677699821275549627825813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH3)) = N3.frac (1215383791161270081983415363587039446872493452700225677699821275549627825813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215383791161270081983415363587039446872493452700225677699821275549627825813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215383791161270081983415363587039446872493452700225677699821275549627825813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH3)) = q11EdgeS002G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 2 3 q11EdgeS002G037082P01AtanH3 q11EdgeS002G037082P01AtanH2 q11EdgeS002G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb27db0946cffff7 : q11EdgeS002G037082P01AtanH1 = N3.frac (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanH1_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 1 5 = q11EdgeS002G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH1 = N3.frac (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb27db0946cffff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH2 = N3.frac (1215383791161270081983415363587039446872493452700225677699821275549627825813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eed149a9c05f389
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12598737947320470627889 : Int) * (1215383791161270081983415363587039446872493452700225677699821275549627825813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15312301890261711385279821637518771544751801491885222095210412824809501640235819338829558031898757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH2) = N3.frac (-15312301890261711385279821637518771544751801491885222095210412824809501640235819338829558031898757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15312301890261711385279821637518771544751801491885222095210412824809501640235819338829558031898757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH2)) = N3.frac (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH2)) = q11EdgeS002G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 1 4 q11EdgeS002G037082P01AtanH2 q11EdgeS002G037082P01AtanH1 q11EdgeS002G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9af8e81b4d923077 : q11EdgeS002G037082P01AtanH0 = N3.frac (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanH0_exact : hsum (-q11EdgeS002G037082P01AtanDown ^ 2) 0 6 = q11EdgeS002G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge8 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (-12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P01AtanH0 = N3.frac (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9af8e81b4d923077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P01AtanH1 = N3.frac (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb27db0946cffff7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12598737947320470627889 : Int) * (2451752724598389433780970248988313920821371921830048727193622644209854281636404015937691652379846523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30888990088844084029540765919609039676793485469389617074552614765556376487059448984134602045810738454295551617355263479947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH1) = N3.frac (-30888990088844084029540765919609039676793485469389617074552614765556376487059448984134602045810738454295551617355263479947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30888990088844084029540765919609039676793485469389617074552614765556376487059448984134602045810738454295551617355263479947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH1)) = N3.frac (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P01AtanDown ^ 2)) * q11EdgeS002G037082P01AtanH1)) = q11EdgeS002G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P01AtanDown ^ 2) 0 5 q11EdgeS002G037082P01AtanH1 q11EdgeS002G037082P01AtanH0 q11EdgeS002G037082P01AtanH1_exact hBridge33
theorem q11EdgeS002G037082P01AtanP0_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbe57cf3c3217591 : q11EdgeS002G037082P01AtanP1 = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP1_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP1 = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe57cf3c3217591
  have hBridge2 : q11EdgeS002G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP0 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12598737947320470627889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12598737947320470627889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP0 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 0 q11EdgeS002G037082P01AtanP0 q11EdgeS002G037082P01AtanP1 q11EdgeS002G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1c2a7201817667f : q11EdgeS002G037082P01AtanP2 = N3.frac (158728197865252825730070823031105569904596321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP2_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP2 = N3.frac (158728197865252825730070823031105569904596321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1c2a7201817667f
  have hBridge2 : q11EdgeS002G037082P01AtanP1 = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe57cf3c3217591
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12598737947320470627889 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (158728197865252825730070823031105569904596321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP1 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (158728197865252825730070823031105569904596321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158728197865252825730070823031105569904596321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (158728197865252825730070823031105569904596321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP1 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 1 q11EdgeS002G037082P01AtanP1 q11EdgeS002G037082P01AtanP2 q11EdgeS002G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_11bf7836adcc27c6 : q11EdgeS002G037082P01AtanP3 = N3.frac (1999774969754752893507988259596958596405316243264464151817949396369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP3_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP3 = N3.frac (1999774969754752893507988259596958596405316243264464151817949396369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11bf7836adcc27c6
  have hBridge2 : q11EdgeS002G037082P01AtanP2 = N3.frac (158728197865252825730070823031105569904596321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1c2a7201817667f
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158728197865252825730070823031105569904596321 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1999774969754752893507988259596958596405316243264464151817949396369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP2 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (1999774969754752893507988259596958596405316243264464151817949396369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1999774969754752893507988259596958596405316243264464151817949396369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1999774969754752893507988259596958596405316243264464151817949396369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP2 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 2 q11EdgeS002G037082P01AtanP2 q11EdgeS002G037082P01AtanP3 q11EdgeS002G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5de76efb07b826e7 : q11EdgeS002G037082P01AtanP4 = N3.frac (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP4_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP4 = N3.frac (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de76efb07b826e7
  have hBridge2 : q11EdgeS002G037082P01AtanP3 = N3.frac (1999774969754752893507988259596958596405316243264464151817949396369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11bf7836adcc27c6
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1999774969754752893507988259596958596405316243264464151817949396369 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP3 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP3 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 3 q11EdgeS002G037082P01AtanP3 q11EdgeS002G037082P01AtanP4 q11EdgeS002G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ba0872b18ac4836 : q11EdgeS002G037082P01AtanP5 = N3.frac (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP5_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP5 = N3.frac (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ba0872b18ac4836
  have hBridge2 : q11EdgeS002G037082P01AtanP4 = N3.frac (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de76efb07b826e7
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25194640797550851703241153277939233743709793198016235500946541589574094378317801966735041 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP4 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP4 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 4 q11EdgeS002G037082P01AtanP4 q11EdgeS002G037082P01AtanP5 q11EdgeS002G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3365b131493e77f9 : q11EdgeS002G037082P01AtanP6 = N3.frac (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanP6_exact : (q11EdgeS002G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P01AtanP6 = N3.frac (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3365b131493e77f9
  have hBridge2 : q11EdgeS002G037082P01AtanP5 = N3.frac (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ba0872b18ac4836
  have hBridge3 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (112244099833 : Int) * (112244099833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12598737947320470627889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P01AtanDown ^ 2) = (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanDown) := pow_two q11EdgeS002G037082P01AtanDown
  have hBridge10 : (q11EdgeS002G037082P01AtanDown ^ 2) = N3.frac (12598737947320470627889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317420677085212402371622837873560879614345120889203844858230352243185273049305727825444043845166764680568158449 : Int) * (12598737947320470627889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P01AtanP5 * (q11EdgeS002G037082P01AtanDown ^ 2)) = N3.frac (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P01AtanP5 * (q11EdgeS002G037082P01AtanDown ^ 2)) = q11EdgeS002G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P01AtanDown ^ 2) 5 q11EdgeS002G037082P01AtanP5 q11EdgeS002G037082P01AtanP6 q11EdgeS002G037082P01AtanP5_exact hBridge19
def q11EdgeS002G037082P01AtanSeries : QI := ⟨((15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Rat) / (45045 * 2 ^ 520)), ((15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082P01AtanShifted : QI := ⟨((15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Rat) / (45045 * 2 ^ 520)), ((15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082P01AtanPositive : QI := ⟨((4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G037082P01AtanValue : QI := ⟨((100953263813 : Rat) / 68719476736), ((807626110505 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6f2a61f8e970c9ac : q11EdgeS002G037082P01AtanSeries.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0534d92c487342d4 : q11EdgeS002G037082P01AtanSeries.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanSeries_exact : atser q11EdgeS002G037082P01AtanRatio = q11EdgeS002G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P01AtanRatio q11EdgeS002G037082P01AtanDown q11EdgeS002G037082P01AtanUp q11EdgeS002G037082P01AtanH0 q11EdgeS002G037082P01AtanP6 q11EdgeS002G037082P01AtanSeries
    q11EdgeS002G037082P01AtanDown_exact q11EdgeS002G037082P01AtanUp_exact q11EdgeS002G037082P01AtanH0_exact q11EdgeS002G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01AtanDown = N3.frac (112244099833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P01AtanUp = N3.frac (56122049917) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082P01AtanH0 = N3.frac (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9af8e81b4d923077
  have hBridge7 : q11EdgeS002G037082P01AtanP6 = N3.frac (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3365b131493e77f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (112244099833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112244099833 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (112244099833 : Int) * (8916606837482294179128219165070827104875637086683869854883682055647787633801295290407586547069866847471108939268214801067893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1000836508037973034211942616871713824075543370207221562902343231256760936653975433861221871649897888053564135362440236094752816902961869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) = N3.frac (1000836508037973034211942616871713824075543370207221562902343231256760936653975433861221871649897888053564135362440236094752816902961869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (112244099833 : Int) * (3999099929657622850004846976434424325581180704783391183896594340236424896890615699234344583568978502045589230346421350458411470384161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) = N3.frac (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat)) = N3.frac (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1000836508037973034211942616871713824075543370207221562902343231256760936653975433861221871649897888053564135362440236094752816902961869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) - ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat))) = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1000836508037973034211942616871713824075543370207221562902343231256760936653975433861221871649897888053564135362440236094752816902961869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (448875371746633496685406028556793722378417742773720260685581397074200044949596999825696875100439234425435912288313351235136617396392090145945113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15729182245142204708828218636118720817404741091202367993485142212498140074599317097112961666558888364840861061892411633291719363119506196236977881633374388254817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) + ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat))) = N3.frac (15729182245142204708828218636118720817404741091202367993485142212498140074599317097112961666558888364840861061892411633291719363119506196236977881633374388254817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56122049917 : Int) * 1099511627776 - (112244099833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082P01AtanUp - q11EdgeS002G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15729182245142204708828218636118720817404741091202367993485142212498140074599317097112961666558888364840861061892411633291719363119506196236977881633374388254817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) + ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P01AtanUp - q11EdgeS002G037082P01AtanDown)) = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082P01AtanSeries.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2a61f8e970c9ac
  have hBridge52 : q11EdgeS002G037082P01AtanSeries.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0534d92c487342d4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) - ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat))) = q11EdgeS002G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanH0) + ((q11EdgeS002G037082P01AtanDown * q11EdgeS002G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P01AtanUp - q11EdgeS002G037082P01AtanDown)) = q11EdgeS002G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc65af3ac34a4904 : q11EdgeS002G037082P01AtanShifted.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17b2932a2bf24f0f : q11EdgeS002G037082P01AtanShifted.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanShifted_exact : atanS q11EdgeS002G037082P01AtanReduced = q11EdgeS002G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P01AtanReduced q11EdgeS002G037082P01AtanRatio q11EdgeS002G037082P01AtanIndex q11EdgeS002G037082P01AtanSeries q11EdgeS002G037082P01AtanShifted
    q11EdgeS002G037082P01AtanIndex_exact q11EdgeS002G037082P01AtanRatio_exact q11EdgeS002G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01AtanSeries.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2a61f8e970c9ac
  have hBridge5 : q11EdgeS002G037082P01AtanSeries.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0534d92c487342d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082P01AtanSeries.lo) = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082P01AtanSeries.hi) = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082P01AtanShifted.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc65af3ac34a4904
  have hBridge17 : q11EdgeS002G037082P01AtanShifted.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17b2932a2bf24f0f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082P01AtanSeries.lo) = q11EdgeS002G037082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082P01AtanSeries.hi) = q11EdgeS002G037082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85c7d67c62a2bcdf : q11EdgeS002G037082P01AtanPositive.lo = N3.frac (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3e9972374987e47 : q11EdgeS002G037082P01AtanPositive.hi = N3.frac (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P01AtanPositive_exact : atanP q11EdgeS002G037082P01AtanMagnitude = q11EdgeS002G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P01AtanMagnitude q11EdgeS002G037082P01AtanReduced q11EdgeS002G037082P01AtanShifted q11EdgeS002G037082P01AtanPositive
    q11EdgeS002G037082P01AtanReduced_exact q11EdgeS002G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01AtanMagnitude = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt7 : (1 : Int) * 517346214475000000000 < (5067777987843273546287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4550431773368273546286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P01AtanShifted.lo = N3.frac (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc65af3ac34a4904
  have hBridge24 : q11EdgeS002G037082P01AtanShifted.hi = N3.frac (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17b2932a2bf24f0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15729182245282823872277202506181304864620774267444813596821485837988590799845641967088098008917207553253356057733306037404083124447831650301451422444996229232737 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P01AtanShifted.hi) = N3.frac (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15729182245139094002502014465986690953626842510706285558527720331091588995517592890801460959350096285496415017997843362419561351595446699478420884448662988621727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P01AtanShifted.lo) = N3.frac (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P01AtanPositive.lo = N3.frac (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85c7d67c62a2bcdf
  have hBridge46 : q11EdgeS002G037082P01AtanPositive.hi = N3.frac (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3e9972374987e47
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P01AtanShifted.hi) = q11EdgeS002G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P01AtanShifted.lo) = q11EdgeS002G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P01AtanValue_exact : atanI q11EdgeS002G037082P01AtanArgument = q11EdgeS002G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P01AtanArgument q11EdgeS002G037082P01AtanMagnitude q11EdgeS002G037082P01AtanPositive q11EdgeS002G037082P01AtanValue
    q11EdgeS002G037082P01AtanMagnitude_exact q11EdgeS002G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01AtanArgument = N3.frac (5067777987843273546287) (517346214475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt7 : (0 : Int) * 517346214475000000000 ≤ (5067777987843273546287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067777987843273546287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P01AtanPositive.lo = N3.frac (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85c7d67c62a2bcdf
  have hBridge10 : q11EdgeS002G037082P01AtanPositive.hi = N3.frac (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3e9972374987e47
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1615252221008 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1697577368026942805690517733268719873114163537141496757751846199043702167994740122211918561278353768137364549369321116144577118730850348415970586413318682560112748749737951232 rfl
  have hInt13 : (4332264253184110954592822132361308587248069670783424847160642749247399735466349320102102620949485077695304495568121758000162543751739669159594364654874519490609196318255374307 : Int) * 1099511627776 < ((1615252221008 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1251420230626691405004364864603264203117809282138700311093650994474104769186231184282419464898053287039869264361197751827626707691337802185773084091950155839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P01AtanPositive.lo) = N3.frac (1615252221008) 1099511627776 := root129_rdn_cert (1615252221008 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1615252221010 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1762813624173345833713647147180252078256570470122609427619747064069545776604521339163019518573685883037162026155655291540577233858856893572668656405969364665878453218101428223 rfl
  have hInt17 : (4332264253186852384313667356106579739697149776764776345420635726192025395117981306578698862543942318942988836755969862974087229300883614642777957219837885639793489927129374749 : Int) * 1099511627776 ≤ (1615252221010 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1186183974480288376981235450691731997975402349157587641225750129448261160576449967331318507602721172140071787574863576431626592563331257029075014099299473734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G037082P01AtanPositive.hi) = N3.frac (1615252221010) 1099511627776 := root129_rup_cert (1615252221010 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P01AtanValue.lo = N3.frac (100953263813) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G037082P01AtanValue.hi = N3.frac (807626110505) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615252221008 : Int) * 68719476736 = (100953263813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P01AtanPositive.lo) = q11EdgeS002G037082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615252221010 : Int) * 549755813888 = (807626110505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P01AtanPositive.hi) = q11EdgeS002G037082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P01 : EV := ⟨⟨((-40448265321 : Rat) / 137438953472), ((-323586122565 : Rat) / 1099511627776)⟩, ⟨((1547370410301 : Rat) / 2199023255552), ((1547370410303 : Rat) / 2199023255552)⟩, ⟨((100953263813 : Rat) / 68719476736), ((807626110505 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G037082P01AtU_exact : edge q11EdgeS002G037082P01U q11EdgeS002G037082Y = q11EdgeS002G037082P01 := by
  refine q11Edge082_exact q11EdgeS002G037082P01U q11EdgeS002G037082Y q11EdgeS002G037082P01LogArgument q11EdgeS002G037082P01AtanArgument q11EdgeS002G037082P01LogValue q11EdgeS002G037082P01AtanValue q11EdgeS002G037082P01
    q11EdgeS002G037082P01LogArgument_exact q11EdgeS002G037082P01AtanArgument_exact q11EdgeS002G037082P01LogValue_exact q11EdgeS002G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P01U = N3.frac (5067777987843273546287) (2520415103116387002500) := rfl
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
  have hInt17 : 0 < (2520415103116387002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520415103116387002499 rfl
  have hInt18 : (0 : Int) * 2520415103116387002500 ≤ (5067777987843273546287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067777987843273546287 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P01LogValue.lo = N3.frac (1547370410301) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P01LogValue.hi = N3.frac (1547370410303) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1547370410301 : Int) * (2199023255552 : Int) = (1547370410301 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) = N3.frac (1547370410301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1547370410303 : Int) * (2199023255552 : Int) = (1547370410303 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) = N3.frac (1547370410303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P01AtanValue.lo = N3.frac (100953263813) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G037082P01AtanValue.hi = N3.frac (807626110505) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1547370410301 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651652845251 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-651652845251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5067777987843273546287 : Int) * (-651652845251 : Int) * (5542451425397427126997488762880000 : Int) = (-3302431944878456895499824396633037 : Int) * 2520415103116387002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3302431944878456895499824396633037) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541255022011467492870848512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (100953263813 : Int) * (541255022011467492870848512 : Int) = (163211840226723607166171875 : Int) * 1008166041246554801 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.lo) = N3.frac (163211840226723607166171875) (541255022011467492870848512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541255022011467492870848512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3302431944878456895499824396633037 : Int) * 541255022011467492870848512 + (163211840226723607166171875 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-1631142700956807158118224396633037 : Int) * 5542451425397427126997488762880000 * 541255022011467492870848512 := rfl
  have hBridge57 : ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.lo)) = N3.frac (-1631142700956807158118224396633037) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1547370410303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651652845249 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-651652845249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5067777987843273546287 : Int) * (-651652845249 : Int) * (5542451425397427126997488762880000 : Int) = (-3302431944868321339524137849540463 : Int) * 2520415103116387002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3302431944868321339524137849540463) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (807626110505 : Int) * (4330040176091739942966788096 : Int) = (1305694721815405564249609375 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.hi) = N3.frac (1305694721815405564249609375) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3302431944868321339524137849540463 : Int) * 4330040176091739942966788096 + (1305694721815405564249609375 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-1631142700944602217284637849540463 : Int) * 5542451425397427126997488762880000 * 4330040176091739942966788096 := rfl
  have hBridge77 : ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.hi)) = N3.frac (-1631142700944602217284637849540463) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-323586122568 : Int) * 5542451425397427126997488762880000 ≤ (-1631142700956807158118224396633037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1877931338159981260664403067404288 rfl
  have hInt80 : (-1631142700956807158118224396633037 : Int) * 1099511627776 < ((-323586122568 : Int)+1) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3664520087237445866333085695475711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.lo))) = N3.frac (-323586122568) 1099511627776 := root129_rdn_cert (-323586122568 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-323586122565 : Int)-1) * 5542451425397427126997488762880000 < (-1631142700944602217284637849540463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4212502850211641732600744443379711 rfl
  have hInt84 : (-1631142700944602217284637849540463 : Int) * 1099511627776 ≤ (-323586122565 : Int) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329948575185785394396744319500288 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.hi))) = N3.frac (-323586122565) 1099511627776 := root129_rup_cert (-323586122565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P01.g.lo = N3.frac (-40448265321) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-323586122568 : Int) * 137438953472 = (-40448265321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.lo))) = q11EdgeS002G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P01.g.hi = N3.frac (-323586122565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-323586122565 : Int) * 1099511627776 = (-323586122565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P01AtanValue.hi))) = q11EdgeS002G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P01.l.lo = N3.frac (1547370410301) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547370410301 : Int) * 2199023255552 = (1547370410301 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.lo) = q11EdgeS002G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P01.l.hi = N3.frac (1547370410303) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1547370410303 : Int) * 2199023255552 = (1547370410303 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P01LogValue.hi) = q11EdgeS002G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P01.a.lo = N3.frac (100953263813) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100953263813 : Int) * 68719476736 = (100953263813 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G037082P01AtanValue.lo = q11EdgeS002G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P01.a.hi = N3.frac (807626110505) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (807626110505 : Int) * 549755813888 = (807626110505 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G037082P01AtanValue.hi = q11EdgeS002G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P01_exact : edge (q11EdgeS002G037082X - pinnedEdge 1) q11EdgeS002G037082Y = q11EdgeS002G037082P01 := by
  rw [q11EdgeS002G037082P01U_exact]
  exact q11EdgeS002G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
