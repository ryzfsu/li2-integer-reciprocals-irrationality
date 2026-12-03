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
def q11EdgeS003G014082P01U : Rat := ((202400397130590023207 : Rat) / 101408230901389902500)
def q11EdgeS003G014082P01LogArgument : Rat := ((41704411125618432869750780519204798564849 : Rat) / 10283629294549609917298906328959506250000)
def q11EdgeS003G014082P01AtanArgument : Rat := ((202400397130590023207 : Rat) / 27175179245000000000)
theorem q11EdgeS003G014082P01U_exact : q11EdgeS003G014082X - pinnedEdge 1 = q11EdgeS003G014082P01U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (12 : Int) * 202816461802779805000) * (101408230901389902500 : Int) = (202400397130590023207 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 1) = N3.frac (202400397130590023207) (101408230901389902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P01U = N3.frac (202400397130590023207) (101408230901389902500) := rfl
  have hInt9 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202400397130590023207 : Int) * 101408230901389902500 = (202400397130590023207 : Int) * 101408230901389902500 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 1) = q11EdgeS003G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P01LogArgument_exact : q11EdgeS003G014082P01U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P01LogArgument := by
  have hBridge1 : q11EdgeS003G014082P01U = N3.frac (202400397130590023207) (101408230901389902500) := rfl
  have hInt2 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202400397130590023207 : Int) * (202400397130590023207 : Int) * (10283629294549609917298906328959506250000 : Int) = (40965920758620554099725780519204798564849 : Int) * 101408230901389902500 * 101408230901389902500 := rfl
  have hBridge6 : (q11EdgeS003G014082P01U * q11EdgeS003G014082P01U) = N3.frac (40965920758620554099725780519204798564849) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01U ^ 2) = (q11EdgeS003G014082P01U * q11EdgeS003G014082P01U) := pow_two q11EdgeS003G014082P01U
  have hBridge8 : (q11EdgeS003G014082P01U ^ 2) = N3.frac (40965920758620554099725780519204798564849) (10283629294549609917298906328959506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40965920758620554099725780519204798564849 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 10283629294549609917298906328959506250000) * (10283629294549609917298906328959506250000 : Int) = (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P01U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P01LogArgument = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := rfl
  have hInt23 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 = (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P01U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P01AtanArgument_exact : q11EdgeS003G014082P01U / q11EdgeS003G014082Y = q11EdgeS003G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P01U = N3.frac (202400397130590023207) (101408230901389902500) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202400397130590023207 : Int) * 40563292360555961 * (27175179245000000000 : Int) = (202400397130590023207 : Int) * 101408230901389902500 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P01U / q11EdgeS003G014082Y) = N3.frac (202400397130590023207) (27175179245000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P01AtanArgument = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hInt10 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202400397130590023207 : Int) * 27175179245000000000 = (202400397130590023207 : Int) * 27175179245000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P01U / q11EdgeS003G014082Y) = q11EdgeS003G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P01LogK : Int := 2
def q11EdgeS003G014082P01LogDown : Rat := ((1114744698801 : Rat) / 1099511627776)
def q11EdgeS003G014082P01LogUp : Rat := ((557372349401 : Rat) / 549755813888)
def q11EdgeS003G014082P01LogY : Rat := ((15233071025 : Rat) / 2214256326577)
theorem q11EdgeS003G014082P01LogK_exact : logRed q11EdgeS003G014082P01LogArgument = q11EdgeS003G014082P01LogK := by
  have hBridge1 : q11EdgeS003G014082P01LogArgument = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := rfl
  have hInt2 : (10283629294549609917298906328959506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1210950304011899589817336560128836787649 : Int) * 41704411125618432869750780519204798564849 + (-4910909162971409272454232165770076927371 : Int) * 10283629294549609917298906328959506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P01LogArgument.num = (41704411125618432869750780519204798564849 : Int) ∧ q11EdgeS003G014082P01LogArgument.den = (10283629294549609917298906328959506250000 : Nat) := N3.canonical hInt2 (1210950304011899589817336560128836787649) (-4910909162971409272454232165770076927371) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41704411125618432869750780519204798564849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41704411125618432869750780519204798564849 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41704411125618432869750780519204798564849 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10283629294549609917298906328959506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10283629294549609917298906328959506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10283629294549609917298906328959506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41704411125618432869750780519204798564849 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P01LogArgument / pow2z (2 : Int)) = N3.frac (41704411125618432869750780519204798564849) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41704411125618432869750780519204798564849 : Int) * 3 ≤ (4 : Int) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39424835335938460067530159705737704305453 rfl
  have hBridge42 : (q11EdgeS003G014082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt45 : (2 : Int) * 41134517178198439669195625315838025000000 ≤ (41704411125618432869750780519204798564849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42844199020458419270861090925938345694547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41704411125618432869750780519204798564849 : Int) - (Nat.log2 10283629294549609917298906328959506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G014082P01LogDown_exact : rdn (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK) = q11EdgeS003G014082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogArgument = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := rfl
  have hInt10 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41704411125618432869750780519204798564849 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK) = N3.frac (41704411125618432869750780519204798564849) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41134517178198439669195625315838025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1114744698801 : Int) * 41134517178198439669195625315838025000000 ≤ (41704411125618432869750780519204798564849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32867466444216259466668825619604660645824 rfl
  have hInt18 : (41704411125618432869750780519204798564849 : Int) * 1099511627776 < ((1114744698801 : Int)+1) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8267050733982180202526799696233364354175 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK)) = N3.frac (1114744698801) 1099511627776 := root129_rdn_cert (1114744698801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P01LogDown = N3.frac (1114744698801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1114744698801 : Int) * 1099511627776 = (1114744698801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK)) = q11EdgeS003G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P01LogUp_exact : rup (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK) = q11EdgeS003G014082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogArgument = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := rfl
  have hInt10 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41704411125618432869750780519204798564849 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (41704411125618432869750780519204798564849 : Int) * 10283629294549609917298906328959506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK) = N3.frac (41704411125618432869750780519204798564849) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41134517178198439669195625315838025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1114744698802 : Int)-1) * 41134517178198439669195625315838025000000 < (41704411125618432869750780519204798564849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32867466444216259466668825619604660645823 rfl
  have hInt18 : (41704411125618432869750780519204798564849 : Int) * 1099511627776 ≤ (1114744698802 : Int) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8267050733982180202526799696233364354176 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK)) = N3.frac (1114744698802) 1099511627776 := root129_rup_cert (1114744698802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P01LogUp = N3.frac (557372349401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1114744698802 : Int) * 549755813888 = (557372349401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P01LogArgument / pow2z q11EdgeS003G014082P01LogK)) = q11EdgeS003G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P01LogY_exact : logCoordinate q11EdgeS003G014082P01LogDown = q11EdgeS003G014082P01LogY := by
  have hBridge1 : q11EdgeS003G014082P01LogDown = N3.frac (1114744698801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1114744698801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (15233071025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P01LogDown - (1 : Rat)) = N3.frac (15233071025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1114744698801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2214256326577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P01LogDown + (1 : Rat)) = N3.frac (2214256326577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15233071025 : Int) * 1099511627776 * (2214256326577 : Int) = (15233071025 : Int) * 1099511627776 * (2214256326577 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P01LogDown - (1 : Rat)) / (q11EdgeS003G014082P01LogDown + (1 : Rat))) = N3.frac (15233071025) (2214256326577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P01LogDown = ((q11EdgeS003G014082P01LogDown - (1 : Rat)) / (q11EdgeS003G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P01LogDown = N3.frac (15233071025) (2214256326577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt23 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15233071025 : Int) * 2214256326577 = (15233071025 : Int) * 2214256326577 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P01LogDown = q11EdgeS003G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P01LogH0 : Rat := ((1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132 : Rat) / 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757)
def q11EdgeS003G014082P01LogH1 : Rat := ((133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311 : Rat) / 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933)
def q11EdgeS003G014082P01LogH2 : Rat := ((81679915893833818343465089913581920074914583969455458329731250117921352307552 : Rat) / 408385773156606740668107248493769095374128094001108553257276961589045416553385)
def q11EdgeS003G014082P01LogH3 : Rat := ((2379922191030506622548228901342354859074842096320559 : Rat) / 16658842088981973040151923287895887939980120020471413)
def q11EdgeS003G014082P01LogH4 : Rat := ((53934330295724645092861844 : Rat) / 485390176898840737577155971)
def q11EdgeS003G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P01LogP1 : Rat := ((232046452852694550625 : Rat) / 4902931079786270076536929)
def q11EdgeS003G014082P01LogP2 : Rat := ((53845556281517794951619261665570687890625 : Rat) / 24038733173134160231099456403890170187561500751041)
def q11EdgeS003G014082P01LogP3 : Rat := ((12494670337006329910008723483567168622236982057568613525390625 : Rat) / 117860251993248698605514357429659190584163952092672021142071273185871693089)
def q11EdgeS003G014082P01LogP4 : Rat := ((2899343931266100465380133363806226943126011409988420312960763235449756011962890625 : Rat) / 577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681)
def q11EdgeS003G014082P01LogP5 : Rat := ((672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625 : Rat) / 2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649)
def q11EdgeS003G014082P01LogP6 : Rat := ((156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625 : Rat) / 13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921)
theorem q11EdgeS003G014082P01LogH6_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 6 0 = q11EdgeS003G014082P01LogH6 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P01LogH5_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 5 1 = q11EdgeS003G014082P01LogH5 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4902931079786270076536929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH6)) = q11EdgeS003G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 5 0 q11EdgeS003G014082P01LogH6 q11EdgeS003G014082P01LogH5 q11EdgeS003G014082P01LogH6_exact hBridge32
theorem q11EdgeS003G014082P01LogH4_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 4 2 = q11EdgeS003G014082P01LogH4 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH4 = N3.frac (53934330295724645092861844) (485390176898840737577155971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53932241877648970841906219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (1 : Int) * (53932241877648970841906219 : Int) = (232046452852694550625 : Int) * 4902931079786270076536929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH5) = N3.frac (232046452852694550625) (53932241877648970841906219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53932241877648970841906219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485390176898840737577155971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53932241877648970841906219 + (232046452852694550625 : Int) * 9) * (485390176898840737577155971 : Int) = (53934330295724645092861844 : Int) * 9 * 53932241877648970841906219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH5)) = N3.frac (53934330295724645092861844) (485390176898840737577155971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485390176898840737577155971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485390176898840737577155971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53934330295724645092861844 : Int) * 485390176898840737577155971 = (53934330295724645092861844 : Int) * 485390176898840737577155971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH5)) = q11EdgeS003G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 4 1 q11EdgeS003G014082P01LogH5 q11EdgeS003G014082P01LogH4 q11EdgeS003G014082P01LogH5_exact hBridge32
theorem q11EdgeS003G014082P01LogH3_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 3 3 = q11EdgeS003G014082P01LogH3 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH3 = N3.frac (2379922191030506622548228901342354859074842096320559) (16658842088981973040151923287895887939980120020471413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH4 = N3.frac (53934330295724645092861844) (485390176898840737577155971) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485390176898840737577155971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2379834584140281862878846183985126848568588574353059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (53934330295724645092861844 : Int) * (2379834584140281862878846183985126848568588574353059 : Int) = (12515270032108524197531051032572929464788852500 : Int) * 4902931079786270076536929 * 485390176898840737577155971 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH4) = N3.frac (12515270032108524197531051032572929464788852500) (2379834584140281862878846183985126848568588574353059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2379834584140281862878846183985126848568588574353059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16658842088981973040151923287895887939980120020471413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2379834584140281862878846183985126848568588574353059 + (12515270032108524197531051032572929464788852500 : Int) * 7) * (16658842088981973040151923287895887939980120020471413 : Int) = (2379922191030506622548228901342354859074842096320559 : Int) * 7 * 2379834584140281862878846183985126848568588574353059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH4)) = N3.frac (2379922191030506622548228901342354859074842096320559) (16658842088981973040151923287895887939980120020471413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16658842088981973040151923287895887939980120020471413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16658842088981973040151923287895887939980120020471413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2379922191030506622548228901342354859074842096320559 : Int) * 16658842088981973040151923287895887939980120020471413 = (2379922191030506622548228901342354859074842096320559 : Int) * 16658842088981973040151923287895887939980120020471413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH4)) = q11EdgeS003G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 3 2 q11EdgeS003G014082P01LogH4 q11EdgeS003G014082P01LogH3 q11EdgeS003G014082P01LogH4_exact hBridge32
theorem q11EdgeS003G014082P01LogH2_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 2 4 = q11EdgeS003G014082P01LogH2 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH2 = N3.frac (81679915893833818343465089913581920074914583969455458329731250117921352307552) (408385773156606740668107248493769095374128094001108553257276961589045416553385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH3 = N3.frac (2379922191030506622548228901342354859074842096320559) (16658842088981973040151923287895887939980120020471413) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16658842088981973040151923287895887939980120020471413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81677154631321348133621449698753819074825618800221710651455392317809083310677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (2379922191030506622548228901342354859074842096320559 : Int) * (81677154631321348133621449698753819074825618800221710651455392317809083310677 : Int) = (552252502494041968728042965620200017793033846749535655171560022453799375 : Int) * 4902931079786270076536929 * 16658842088981973040151923287895887939980120020471413 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH3) = N3.frac (552252502494041968728042965620200017793033846749535655171560022453799375) (81677154631321348133621449698753819074825618800221710651455392317809083310677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81677154631321348133621449698753819074825618800221710651455392317809083310677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (408385773156606740668107248493769095374128094001108553257276961589045416553385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81677154631321348133621449698753819074825618800221710651455392317809083310677 + (552252502494041968728042965620200017793033846749535655171560022453799375 : Int) * 5) * (408385773156606740668107248493769095374128094001108553257276961589045416553385 : Int) = (81679915893833818343465089913581920074914583969455458329731250117921352307552 : Int) * 5 * 81677154631321348133621449698753819074825618800221710651455392317809083310677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH3)) = N3.frac (81679915893833818343465089913581920074914583969455458329731250117921352307552) (408385773156606740668107248493769095374128094001108553257276961589045416553385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (408385773156606740668107248493769095374128094001108553257276961589045416553385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (408385773156606740668107248493769095374128094001108553257276961589045416553385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81679915893833818343465089913581920074914583969455458329731250117921352307552 : Int) * 408385773156606740668107248493769095374128094001108553257276961589045416553385 = (81679915893833818343465089913581920074914583969455458329731250117921352307552 : Int) * 408385773156606740668107248493769095374128094001108553257276961589045416553385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH3)) = q11EdgeS003G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 2 3 q11EdgeS003G014082P01LogH3 q11EdgeS003G014082P01LogH2 q11EdgeS003G014082P01LogH3_exact hBridge32
theorem q11EdgeS003G014082P01LogH1_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 1 5 = q11EdgeS003G014082P01LogH1 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH1 = N3.frac (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311) (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH2 = N3.frac (81679915893833818343465089913581920074914583969455458329731250117921352307552) (408385773156606740668107248493769095374128094001108553257276961589045416553385) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408385773156606740668107248493769095374128094001108553257276961589045416553385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (81679915893833818343465089913581920074914583969455458329731250117921352307552 : Int) * (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) = (3790706950494113080478802888223303582793691767114434598108326693962366562865976034096871886764000 : Int) * 4902931079786270076536929 * 408385773156606740668107248493769095374128094001108553257276961589045416553385 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH2) = N3.frac (3790706950494113080478802888223303582793691767114434598108326693962366562865976034096871886764000) (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 + (3790706950494113080478802888223303582793691767114434598108326693962366562865976034096871886764000 : Int) * 3) * (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) = (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311 : Int) * 3 * 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH2)) = N3.frac (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311) (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311 : Int) * 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 = (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311 : Int) * 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH2)) = q11EdgeS003G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 1 4 q11EdgeS003G014082P01LogH2 q11EdgeS003G014082P01LogH1 q11EdgeS003G014082P01LogH2_exact hBridge32
theorem q11EdgeS003G014082P01LogH0_exact : hsum (q11EdgeS003G014082P01LogY ^ 2) 0 6 = q11EdgeS003G014082P01LogH0 := by
  have hBridge1 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt2 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge6 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge8 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P01LogH0 = N3.frac (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132) (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P01LogH1 = N3.frac (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311) (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933) := rfl
  have hInt19 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232046452852694550625 : Int) * (133489610690422003187680102764735230854853502596956879616728234161586656852938643396190180103343594311 : Int) * (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) = (30975790653399559823209443957283403802499410028281571909172323542709682274429805975991754851633383857053316782990451494375 : Int) * 4902931079786270076536929 * 400457459950414527223798871885541022653812126715569295546390377504678083459127332260468249694370490933 := rfl
  have hBridge23 : ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH1) = N3.frac (30975790653399559823209443957283403802499410028281571909172323542709682274429805975991754851633383857053316782990451494375) (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 + (30975790653399559823209443957283403802499410028281571909172323542709682274429805975991754851633383857053316782990451494375 : Int) * 1) * (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) = (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132 : Int) * 1 * 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH1)) = N3.frac (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132) (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132 : Int) * 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 = (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132 : Int) * 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P01LogY ^ 2) * q11EdgeS003G014082P01LogH1)) = q11EdgeS003G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 0 5 q11EdgeS003G014082P01LogH1 q11EdgeS003G014082P01LogH0 q11EdgeS003G014082P01LogH1_exact hBridge32
theorem q11EdgeS003G014082P01LogP0_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P01LogP0 := by
  have hBridge1 : q11EdgeS003G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P01LogP1_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P01LogP1 := by
  have hBridge1 : q11EdgeS003G014082P01LogP1 = N3.frac (232046452852694550625) (4902931079786270076536929) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (232046452852694550625 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 1 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP0 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232046452852694550625 : Int) * 4902931079786270076536929 = (232046452852694550625 : Int) * 4902931079786270076536929 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP0 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 0 q11EdgeS003G014082P01LogP0 q11EdgeS003G014082P01LogP1 q11EdgeS003G014082P01LogP0_exact hBridge19
theorem q11EdgeS003G014082P01LogP2_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P01LogP2 := by
  have hBridge1 : q11EdgeS003G014082P01LogP2 = N3.frac (53845556281517794951619261665570687890625) (24038733173134160231099456403890170187561500751041) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP1 = N3.frac (232046452852694550625) (4902931079786270076536929) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24038733173134160231099456403890170187561500751041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232046452852694550625 : Int) * (232046452852694550625 : Int) * (24038733173134160231099456403890170187561500751041 : Int) = (53845556281517794951619261665570687890625 : Int) * 4902931079786270076536929 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP1 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (53845556281517794951619261665570687890625) (24038733173134160231099456403890170187561500751041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24038733173134160231099456403890170187561500751041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24038733173134160231099456403890170187561500751041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53845556281517794951619261665570687890625 : Int) * 24038733173134160231099456403890170187561500751041 = (53845556281517794951619261665570687890625 : Int) * 24038733173134160231099456403890170187561500751041 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP1 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 1 q11EdgeS003G014082P01LogP1 q11EdgeS003G014082P01LogP2 q11EdgeS003G014082P01LogP1_exact hBridge19
theorem q11EdgeS003G014082P01LogP3_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P01LogP3 := by
  have hBridge1 : q11EdgeS003G014082P01LogP3 = N3.frac (12494670337006329910008723483567168622236982057568613525390625) (117860251993248698605514357429659190584163952092672021142071273185871693089) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP2 = N3.frac (53845556281517794951619261665570687890625) (24038733173134160231099456403890170187561500751041) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (24038733173134160231099456403890170187561500751041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (117860251993248698605514357429659190584163952092672021142071273185871693089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53845556281517794951619261665570687890625 : Int) * (232046452852694550625 : Int) * (117860251993248698605514357429659190584163952092672021142071273185871693089 : Int) = (12494670337006329910008723483567168622236982057568613525390625 : Int) * 24038733173134160231099456403890170187561500751041 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP2 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (12494670337006329910008723483567168622236982057568613525390625) (117860251993248698605514357429659190584163952092672021142071273185871693089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117860251993248698605514357429659190584163952092672021142071273185871693089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (117860251993248698605514357429659190584163952092672021142071273185871693089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12494670337006329910008723483567168622236982057568613525390625 : Int) * 117860251993248698605514357429659190584163952092672021142071273185871693089 = (12494670337006329910008723483567168622236982057568613525390625 : Int) * 117860251993248698605514357429659190584163952092672021142071273185871693089 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP2 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 2 q11EdgeS003G014082P01LogP2 q11EdgeS003G014082P01LogP3 q11EdgeS003G014082P01LogP2_exact hBridge19
theorem q11EdgeS003G014082P01LogP4_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P01LogP4 := by
  have hBridge1 : q11EdgeS003G014082P01LogP4 = N3.frac (2899343931266100465380133363806226943126011409988420312960763235449756011962890625) (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP3 = N3.frac (12494670337006329910008723483567168622236982057568613525390625) (117860251993248698605514357429659190584163952092672021142071273185871693089) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (117860251993248698605514357429659190584163952092672021142071273185871693089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12494670337006329910008723483567168622236982057568613525390625 : Int) * (232046452852694550625 : Int) * (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 : Int) = (2899343931266100465380133363806226943126011409988420312960763235449756011962890625 : Int) * 117860251993248698605514357429659190584163952092672021142071273185871693089 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP3 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (2899343931266100465380133363806226943126011409988420312960763235449756011962890625) (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2899343931266100465380133363806226943126011409988420312960763235449756011962890625 : Int) * 577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 = (2899343931266100465380133363806226943126011409988420312960763235449756011962890625 : Int) * 577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP3 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 3 q11EdgeS003G014082P01LogP3 q11EdgeS003G014082P01LogP4 q11EdgeS003G014082P01LogP3_exact hBridge19
theorem q11EdgeS003G014082P01LogP5_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P01LogP5 := by
  have hBridge1 : q11EdgeS003G014082P01LogP5 = N3.frac (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625) (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP4 = N3.frac (2899343931266100465380133363806226943126011409988420312960763235449756011962890625) (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2899343931266100465380133363806226943126011409988420312960763235449756011962890625 : Int) * (232046452852694550625 : Int) * (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 : Int) = (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625 : Int) * 577860692569140731924673696804532500221951120801687295160736475475725950157470897922753607062583681 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP4 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625) (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625 : Int) * 2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 = (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625 : Int) * 2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP4 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 4 q11EdgeS003G014082P01LogP4 q11EdgeS003G014082P01LogP5 q11EdgeS003G014082P01LogP4_exact hBridge19
theorem q11EdgeS003G014082P01LogP6_exact : (q11EdgeS003G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P01LogP6 := by
  have hBridge1 : q11EdgeS003G014082P01LogP6 = N3.frac (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625) (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921) := rfl
  have hBridge2 : q11EdgeS003G014082P01LogP5 = N3.frac (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625) (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649) := rfl
  have hBridge3 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hInt4 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge8 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge10 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge9.trans hBridge8
  have hInt11 : (2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672782474850285251445277201981476366112517059444932026695973419211856377150509097581901645660400390625 : Int) * (232046452852694550625 : Int) * (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 : Int) = (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625 : Int) * 2833211149384059021852311237342330361317062397643020390515721009974053929605499263489698114896107840118259778102735749255649 * 4902931079786270076536929 := rfl
  have hBridge15 : (q11EdgeS003G014082P01LogP5 * (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625) (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625 : Int) * 13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 = (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625 : Int) * 13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 := rfl
  have hBridge19 : (q11EdgeS003G014082P01LogP5 * (q11EdgeS003G014082P01LogY ^ 2)) = q11EdgeS003G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01LogY ^ 2) 5 q11EdgeS003G014082P01LogP5 q11EdgeS003G014082P01LogP6 q11EdgeS003G014082P01LogP5_exact hBridge19
def q11EdgeS003G014082P01LogPositive : QI := ⟨((96210955169 : Rat) / 68719476736), ((769687641353 : Rat) / 549755813888)⟩
theorem q11EdgeS003G014082P01LogPositive_exact : logPos q11EdgeS003G014082P01LogArgument q11EdgeS003G014082P01LogK = q11EdgeS003G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P01LogArgument q11EdgeS003G014082P01LogK q11EdgeS003G014082P01LogDown q11EdgeS003G014082P01LogUp q11EdgeS003G014082P01LogY q11EdgeS003G014082P01LogH0 q11EdgeS003G014082P01LogP6 q11EdgeS003G014082P01LogPositive
    q11EdgeS003G014082P01LogDown_exact q11EdgeS003G014082P01LogUp_exact q11EdgeS003G014082P01LogY_exact q11EdgeS003G014082P01LogH0_exact q11EdgeS003G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01LogDown = N3.frac (1114744698801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P01LogUp = N3.frac (557372349401) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P01LogY = N3.frac (15233071025) (2214256326577) := rfl
  have hBridge7 : q11EdgeS003G014082P01LogH0 = N3.frac (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132) (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757) := rfl
  have hBridge8 : q11EdgeS003G014082P01LogP6 = N3.frac (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625) (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1114744698801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114744698800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2214256326577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214256326576 rfl
  have hInt15 : (0 : Int) * 2214256326577 ≤ (15233071025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15233071025 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15233071025 : Int) * (1963446302313806301703474896922192223796526740976641412199303832235562082898885419404336785377854366585811079541978864685659132 : Int) * (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) = (29909316976919833231941611594120308043795186993608956497988296731999001739595659487123175444681037028308046931894888514805509856695850300 : Int) * 2214256326577 * 1963415326523152902143651687478234940392724241566613130627394659912019373216610989598360793623002733201954026225195874234164757 := rfl
  have hBridge21 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0) = N3.frac (29909316976919833231941611594120308043795186993608956497988296731999001739595659487123175444681037028308046931894888514805509856695850300) (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (29909316976919833231941611594120308043795186993608956497988296731999001739595659487123175444681037028308046931894888514805509856695850300 : Int) * (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) = (59818633953839666463883223188240616087590373987217912995976593463998003479191318974246350889362074056616093863789777029611019713391700600 : Int) * 1 * 4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) = N3.frac (59818633953839666463883223188240616087590373987217912995976593463998003479191318974246350889362074056616093863789777029611019713391700600) (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30758320988283174573306657080085689446098715177172574371098785263028565148856431183508426209200155585415872587655161475211311252877904835561150244915627541074417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15233071025 : Int) * (156116786830465873846643793510484736000414966010040278367012641051613466843148121273995929241031005423288404941558837890625 : Int) * (30758320988283174573306657080085689446098715177172574371098785263028565148856431183508426209200155585415872587655161475211311252877904835561150244915627541074417 : Int) = (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 2214256326577 * 13891038999912083832681521583074592734691672353951075230153374237319472928051192255698624242142980061514058464142579011153310876187350885771410361921 := rfl
  have hBridge31 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) = N3.frac (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625) (30758320988283174573306657080085689446098715177172574371098785263028565148856431183508426209200155585415872587655161475211311252877904835561150244915627541074417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2214256326577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15233071025 : Int) * (15233071025 : Int) * (4902931079786270076536929 : Int) = (232046452852694550625 : Int) * 2214256326577 * 2214256326577 := rfl
  have hBridge36 : (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) = N3.frac (232046452852694550625) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082P01LogY ^ 2) = (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogY) := pow_two q11EdgeS003G014082P01LogY
  have hBridge38 : (q11EdgeS003G014082P01LogY ^ 2) = N3.frac (232046452852694550625) (4902931079786270076536929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4902931079786270076536929 - (232046452852694550625 : Int) * 1) * (4902931079786270076536929 : Int) = (4902699033333417381986304 : Int) * 1 * 4902931079786270076536929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2)) = N3.frac (4902699033333417381986304) (4902931079786270076536929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30758320988283174573306657080085689446098715177172574371098785263028565148856431183508426209200155585415872587655161475211311252877904835561150244915627541074417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4902931079786270076536929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30756865255138064397567086393604201532702263766374305672118935003979181816482883421210776958619039590307607064556998397955534799142198899257833803137351566753792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4902699033333417381986304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 4902931079786270076536929 * (30756865255138064397567086393604201532702263766374305672118935003979181816482883421210776958619039590307607064556998397955534799142198899257833803137351566753792 : Int) = (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 30758320988283174573306657080085689446098715177172574371098785263028565148856431183508426209200155585415872587655161475211311252877904835561150244915627541074417 * (4902699033333417381986304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))) = N3.frac (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625) (30756865255138064397567086393604201532702263766374305672118935003979181816482883421210776958619039590307607064556998397955534799142198899257833803137351566753792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (30756865255138064397567086393604201532702263766374305672118935003979181816482883421210776958619039590307607064556998397955534799142198899257833803137351566753792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * (15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 : Int) = (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 1 * 30756865255138064397567086393604201532702263766374305672118935003979181816482883421210776958619039590307607064556998397955534799142198899257833803137351566753792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2)))) = N3.frac (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625) (15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G014082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G014082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G014082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((557372349401 : Int) * 1099511627776 - (1114744698801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1114744698801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1114744698801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1114744698801 : Int) = (1 : Int) * 1099511627776 * (1114744698801 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) / q11EdgeS003G014082P01LogDown) = N3.frac (1) (1114744698801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((59818633953839666463883223188240616087590373987217912995976593463998003479191318974246350889362074056616093863789777029611019713391700600 : Int) * 15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 - (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789) * (131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888 : Int) = (1810325671980341183558080610390866604150587015333399605085912462325397388082728483760495774080308684928966078858297352355337543645751443710445311282429706572075 : Int) * 4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 * 15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) = N3.frac (1810325671980341183558080610390866604150587015333399605085912462325397388082728483760495774080308684928966078858297352355337543645751443710445311282429706572075) (131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1810325671980341183558080610390866604150587015333399605085912462325397388082728483760495774080308684928966078858297352355337543645751443710445311282429706572075 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888) * (62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000 : Int) = (87836508353621545166331061457045958226085613912268866869979396328270455686052976534868413642002244767437117790532381344436475909767855966464133404880259759786942153384234002471 : Int) * 131571034702535053256259202905973528778781906111712307597397666405910944437176779079623879211870336025204763553938270924587565529663850846825177935643115035557888 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogK : Rat) * L2.lo)) = N3.frac (87836508353621545166331061457045958226085613912268866869979396328270455686052976534868413642002244767437117790532381344436475909767855966464133404880259759786942153384234002471) (62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((59818633953839666463883223188240616087590373987217912995976593463998003479191318974246350889362074056616093863789777029611019713391700600 : Int) * 15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 + (2378138101983271290144614864420648065672695606703904423475474578212058631268157865962093475689499649840112461533726751804351806640625 : Int) * 4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789) * (1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992 : Int) = (16292931047823070652022725859751067142779061820271285566553014274523699925145837569067547011379807379657006067887071427380983968189082069587927579412045581804925 : Int) * 4347504808452137542440698934276143727753764136869027162270308750980814219348671030345275127508368439028189515187837338244037737946615846789 * 15378432627569032198783543196802100766351131883187152836059467501989590908241441710605388479309519795153803532278499198977767399571099449628916901568675783376896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) = N3.frac (16292931047823070652022725859751067142779061820271285566553014274523699925145837569067547011379807379657006067887071427380983968189082069587927579412045581804925) (1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1114744698801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((16292931047823070652022725859751067142779061820271285566553014274523699925145837569067547011379807379657006067887071427380983968189082069587927579412045581804925 : Int) * 1114744698801 + (1 : Int) * 1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992) * (394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664 : Int) = (5430977016295107409096849126011512245309843660859811766202118514567558142937872706641915966687881611497319958737011132193246160223754247697935601544276676365439 : Int) * 1184139312322815479306332826153761759009037155005410768376578997653198499934591011716614912906833024226842871985444438321288089766974657621426601420788035320020992 * 1114744698801 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) / q11EdgeS003G014082P01LogDown)) = N3.frac (5430977016295107409096849126011512245309843660859811766202118514567558142937872706641915966687881611497319958737011132193246160223754247697935601544276676365439) (394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5430977016295107409096849126011512245309843660859811766202118514567558142937872706641915966687881611497319958737011132193246160223754247697935601544276676365439 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664) * (188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000 : Int) = (263509525061033475840185445830037431197000184056436009505248148665493377625001043697334759011043019812941085979168431708822915597903521332483623483566908936023846149528512006027 : Int) * 394713104107605159768777608717920586336345718335136922792192999217732833311530337238871637635611008075614290661814812773762696588991552540475533806929345106673664 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) / q11EdgeS003G014082P01LogDown)) + ((q11EdgeS003G014082P01LogK : Rat) * L2.hi)) = N3.frac (263509525061033475840185445830037431197000184056436009505248148665493377625001043697334759011043019812941085979168431708822915597903521332483623483566908936023846149528512006027) (188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1539375282704 : Int) * 62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000 ≤ (87836508353621545166331061457045958226085613912268866869979396328270455686052976534868413642002244767437117790532381344436475909767855966464133404880259759786942153384234002471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31365490772683862845353716019967430381932933088483194008552053101214067287800875028779382248317344809710963362366973290163682880664310160298469943858068641049795231776816234496 rfl
  have hInt114 : (87836508353621545166331061457045958226085613912268866869979396328270455686052976534868413642002244767437117790532381344436475909767855966464133404880259759786942153384234002471 : Int) * 1099511627776 < ((1539375282704 : Int)+1) * 62737958289401556614045716717707409276381447845321801947306473925548050135219945468723239522872131359674817826241622412008078350860524581348980872937734144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31372467516717693768692000697739978894448514756838607938754420824333982847419070439943857274554786549963854463874649121844395470196214421050510929079665502950204768223183765503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogK : Rat) * L2.lo))) = N3.frac (1539375282704) 1099511627776 := root129_rdn_cert (1539375282704 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1539375282706 : Int)-1) * 188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000 < (263509525061033475840185445830037431197000184056436009505248148665493377625001043697334759011043019812941085979168431708822915597903521332483623483566908936023846149528512006027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91524515828405539943163907514784231135173507292431916755343357716003369543884625242445097993516290524439970672578395682030410965341756652865085509945786460284130669905892605951 rfl
  have hInt118 : (263509525061033475840185445830037431197000184056436009505248148665493377625001043697334759011043019812941085979168431708822915597903521332483623483566908936023846149528512006027 : Int) * 1099511627776 ≤ (1539375282706 : Int) * 188213874868204669842137150153122227829144343535965405841919421776644150405659836406169718568616394079024453478724867236024235052581573744046942618813202432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96689359039799129898973242638337996693970836243533489086576064060640780861775211163724620575100103554584482806146471553993824087239817091181857108867415971715869330094107394048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) / q11EdgeS003G014082P01LogDown)) + ((q11EdgeS003G014082P01LogK : Rat) * L2.hi))) = N3.frac (1539375282706) 1099511627776 := root129_rup_cert (1539375282706 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082P01LogPositive.lo = N3.frac (96210955169) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G014082P01LogPositive.hi = N3.frac (769687641353) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1539375282704 : Int) * 68719476736 = (96210955169 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogK : Rat) * L2.lo))) = q11EdgeS003G014082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1539375282706 : Int) * 549755813888 = (769687641353 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P01LogY * q11EdgeS003G014082P01LogP6) / ((1 : Rat) - (q11EdgeS003G014082P01LogY ^ 2))))) + ((q11EdgeS003G014082P01LogUp - q11EdgeS003G014082P01LogDown) / q11EdgeS003G014082P01LogDown)) + ((q11EdgeS003G014082P01LogK : Rat) * L2.hi))) = q11EdgeS003G014082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082P01LogValue : QI := ⟨((96210955169 : Rat) / 68719476736), ((769687641353 : Rat) / 549755813888)⟩
theorem q11EdgeS003G014082P01LogValue_exact : logI q11EdgeS003G014082P01LogArgument = q11EdgeS003G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P01LogArgument q11EdgeS003G014082P01LogK q11EdgeS003G014082P01LogPositive q11EdgeS003G014082P01LogValue q11EdgeS003G014082P01LogK_exact q11EdgeS003G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01LogArgument = N3.frac (41704411125618432869750780519204798564849) (10283629294549609917298906328959506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt7 : (0 : Int) * 10283629294549609917298906328959506250000 < (41704411125618432869750780519204798564849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41704411125618432869750780519204798564848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P01LogPositive.lo = N3.frac (96210955169) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G014082P01LogPositive.hi = N3.frac (769687641353) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G014082P01LogValue.lo = N3.frac (96210955169) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G014082P01LogValue.hi = N3.frac (769687641353) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (96210955169 : Int) * 68719476736 = (96210955169 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G014082P01LogPositive.lo = q11EdgeS003G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (769687641353 : Int) * 549755813888 = (769687641353 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G014082P01LogPositive.hi = q11EdgeS003G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P01AtanMagnitude : Rat := ((202400397130590023207 : Rat) / 27175179245000000000)
def q11EdgeS003G014082P01AtanReduced : Rat := ((27175179245000000000 : Rat) / 202400397130590023207)
def q11EdgeS003G014082P01AtanRatio : Rat := ((-93699680150590023207 : Rat) / 836776767767360092828)
def q11EdgeS003G014082P01AtanDown : Rat := ((-30779979743 : Rat) / 274877906944)
def q11EdgeS003G014082P01AtanUp : Rat := ((-123119918971 : Rat) / 1099511627776)
def q11EdgeS003G014082P01AtanIndex : Nat := 1
theorem q11EdgeS003G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P01AtanArgument = q11EdgeS003G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P01AtanArgument = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt5 : (0 : Int) * 27175179245000000000 ≤ (202400397130590023207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202400397130590023207 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P01AtanMagnitude = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hInt8 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202400397130590023207 : Int) * 27175179245000000000 = (202400397130590023207 : Int) * 27175179245000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P01AtanArgument = q11EdgeS003G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P01AtanMagnitude = q11EdgeS003G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P01AtanMagnitude = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt5 : (1 : Int) * 27175179245000000000 < (202400397130590023207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175225217885590023206 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27175179245000000000 * (202400397130590023207 : Int) = (27175179245000000000 : Int) * 1 * (202400397130590023207 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P01AtanMagnitude) = N3.frac (27175179245000000000) (202400397130590023207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P01AtanReduced = N3.frac (27175179245000000000) (202400397130590023207) := rfl
  have hInt14 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27175179245000000000 : Int) * 202400397130590023207 = (27175179245000000000 : Int) * 202400397130590023207 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P01AtanMagnitude) = q11EdgeS003G014082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P01AtanIndex_exact : atIdx q11EdgeS003G014082P01AtanReduced = q11EdgeS003G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P01AtanReduced = N3.frac (27175179245000000000) (202400397130590023207) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (202400397130590023207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202400397130590023206 rfl
  have hInt12 : (1 : Int) * 202400397130590023207 ≤ (27175179245000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15001036829409976793 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (202400397130590023207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202400397130590023206 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27175179245000000000 : Int) * 8 < (3 : Int) * 202400397130590023207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389799757431770069620 rfl
  have hBridge25 : q11EdgeS003G014082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P01AtanIndex]
theorem q11EdgeS003G014082P01AtanRatio_exact : (q11EdgeS003G014082P01AtanReduced - (q11EdgeS003G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P01AtanReduced * ((q11EdgeS003G014082P01AtanIndex : Rat) / 4)) = q11EdgeS003G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P01AtanReduced = N3.frac (27175179245000000000) (202400397130590023207) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (809601588522360092828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27175179245000000000 : Int) * 4 - (1 : Int) * 202400397130590023207) * (809601588522360092828 : Int) = (-93699680150590023207 : Int) * 202400397130590023207 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P01AtanReduced - ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-93699680150590023207) (809601588522360092828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27175179245000000000 : Int) * (1 : Int) * (202400397130590023207 : Int) = (6793794811250000000 : Int) * 202400397130590023207 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P01AtanReduced * ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6793794811250000000) (202400397130590023207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 202400397130590023207 + (6793794811250000000 : Int) * 1) * (202400397130590023207 : Int) = (209194191941840023207 : Int) * 1 * 202400397130590023207 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P01AtanReduced * ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (209194191941840023207) (202400397130590023207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (809601588522360092828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (202400397130590023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (836776767767360092828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209194191941840023207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-93699680150590023207 : Int) * 202400397130590023207 * (836776767767360092828 : Int) = (-93699680150590023207 : Int) * 809601588522360092828 * (209194191941840023207 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P01AtanReduced - ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P01AtanReduced * ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-93699680150590023207) (836776767767360092828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P01AtanRatio = N3.frac (-93699680150590023207) (836776767767360092828) := rfl
  have hInt35 : (836776767767360092828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (836776767767360092828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-93699680150590023207 : Int) * 836776767767360092828 = (-93699680150590023207 : Int) * 836776767767360092828 := rfl
  have hBridge38 : ((q11EdgeS003G014082P01AtanReduced - ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P01AtanReduced * ((q11EdgeS003G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P01AtanDown_exact : rdn q11EdgeS003G014082P01AtanRatio = q11EdgeS003G014082P01AtanDown := by
  have hBridge1 : q11EdgeS003G014082P01AtanRatio = N3.frac (-93699680150590023207) (836776767767360092828) := rfl
  have hInt2 : 0 < (836776767767360092828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123119918972 : Int) * 836776767767360092828 ≤ (-93699680150590023207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703642752175572535184 rfl
  have hInt4 : (-93699680150590023207 : Int) * 1099511627776 < ((-123119918972 : Int)+1) * 836776767767360092828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133134015591787557643 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P01AtanRatio) = N3.frac (-123119918972) 1099511627776 := root129_rdn_cert (-123119918972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123119918972 : Int) * 274877906944 = (-30779979743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P01AtanRatio) = q11EdgeS003G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P01AtanUp_exact : rup q11EdgeS003G014082P01AtanRatio = q11EdgeS003G014082P01AtanUp := by
  have hBridge1 : q11EdgeS003G014082P01AtanRatio = N3.frac (-93699680150590023207) (836776767767360092828) := rfl
  have hInt2 : 0 < (836776767767360092828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123119918971 : Int)-1) * 836776767767360092828 < (-93699680150590023207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703642752175572535183 rfl
  have hInt4 : (-93699680150590023207 : Int) * 1099511627776 ≤ (-123119918971 : Int) * 836776767767360092828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133134015591787557644 rfl
  have hBridge5 : (rup q11EdgeS003G014082P01AtanRatio) = N3.frac (-123119918971) 1099511627776 := root129_rup_cert (-123119918971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P01AtanUp = N3.frac (-123119918971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123119918971 : Int) * 1099511627776 = (-123119918971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P01AtanRatio) = q11EdgeS003G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P01AtanH0 : Rat := ((8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G014082P01AtanH1 : Rat := ((37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G014082P01AtanH2 : Rat := ((296280405536369522376587746731598339625862625282313359958615077074808453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G014082P01AtanH3 : Rat := ((559734661208362543935518555176596366598910306239 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G014082P01AtanH4 : Rat := ((822609836608242144496055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P01AtanP1 : Rat := ((947407152979490346049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G014082P01AtanP2 : Rat := ((897580313516703423282956422899189769910401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G014082P01AtanP3 : Rat := ((850374009399298346574401982972154873327662882159211363214355649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G014082P01AtanP4 : Rat := ((805650419212743610063957454894756275868909636409504324799488897401963891603567980801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G014082P01AtanP5 : Rat := ((763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G014082P01AtanP6 : Rat := ((723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G014082P01AtanH6_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 6 0 = q11EdgeS003G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P01AtanH5_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 5 1 = q11EdgeS003G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-947407152979490346049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH6)) = q11EdgeS003G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 5 0 q11EdgeS003G014082P01AtanH6 q11EdgeS003G014082P01AtanH5 q11EdgeS003G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3f11ec812eb1adb : q11EdgeS003G014082P01AtanH4 = N3.frac (822609836608242144496055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanH4_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 4 2 = q11EdgeS003G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH4 = N3.frac (822609836608242144496055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3f11ec812eb1adb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-947407152979490346049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-947407152979490346049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH5) = N3.frac (-947407152979490346049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-947407152979490346049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822609836608242144496055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH5)) = N3.frac (822609836608242144496055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822609836608242144496055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822609836608242144496055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH5)) = q11EdgeS003G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 4 1 q11EdgeS003G014082P01AtanH5 q11EdgeS003G014082P01AtanH4 q11EdgeS003G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1ee283ceec122e8 : q11EdgeS003G014082P01AtanH3 = N3.frac (559734661208362543935518555176596366598910306239) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanH3_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 3 3 = q11EdgeS003G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH3 = N3.frac (559734661208362543935518555176596366598910306239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1ee283ceec122e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH4 = N3.frac (822609836608242144496055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3f11ec812eb1adb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-947407152979490346049 : Int) * (822609836608242144496055 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-779346443313938423366098389343386772665336695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH4) = N3.frac (-779346443313938423366098389343386772665336695) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-779346443313938423366098389343386772665336695 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559734661208362543935518555176596366598910306239 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH4)) = N3.frac (559734661208362543935518555176596366598910306239) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559734661208362543935518555176596366598910306239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559734661208362543935518555176596366598910306239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH4)) = q11EdgeS003G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 3 2 q11EdgeS003G014082P01AtanH4 q11EdgeS003G014082P01AtanH3 q11EdgeS003G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2b58c3182cca32a : q11EdgeS003G014082P01AtanH2 = N3.frac (296280405536369522376587746731598339625862625282313359958615077074808453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanH2_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 2 4 = q11EdgeS003G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH2 = N3.frac (296280405536369522376587746731598339625862625282313359958615077074808453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a2b58c3182cca32a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH3 = N3.frac (559734661208362543935518555176596366598910306239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c1ee283ceec122e8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-947407152979490346049 : Int) * (559734661208362543935518555176596366598910306239 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-530296621799354333336023310655065056685206414963301542372350673699711 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH3) = N3.frac (-530296621799354333336023310655065056685206414963301542372350673699711) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-530296621799354333336023310655065056685206414963301542372350673699711 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296280405536369522376587746731598339625862625282313359958615077074808453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH3)) = N3.frac (296280405536369522376587746731598339625862625282313359958615077074808453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296280405536369522376587746731598339625862625282313359958615077074808453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296280405536369522376587746731598339625862625282313359958615077074808453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH3)) = q11EdgeS003G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 2 3 q11EdgeS003G014082P01AtanH3 q11EdgeS003G014082P01AtanH2 q11EdgeS003G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39b5dd791fb6525f : q11EdgeS003G014082P01AtanH1 = N3.frac (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanH1_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 1 5 = q11EdgeS003G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH1 = N3.frac (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39b5dd791fb6525f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH2 = N3.frac (296280405536369522376587746731598339625862625282313359958615077074808453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a2b58c3182cca32a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-947407152979490346049 : Int) * (296280405536369522376587746731598339625862625282313359958615077074808453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-280698175492820678560759907536861672294813681764969708357851077300824549565048794289360352197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH2) = N3.frac (-280698175492820678560759907536861672294813681764969708357851077300824549565048794289360352197) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-280698175492820678560759907536861672294813681764969708357851077300824549565048794289360352197 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH2)) = N3.frac (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH2)) = q11EdgeS003G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 1 4 q11EdgeS003G014082P01AtanH2 q11EdgeS003G014082P01AtanH1 q11EdgeS003G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98c322997972c876 : q11EdgeS003G014082P01AtanH0 = N3.frac (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanH0_exact : hsum (-q11EdgeS003G014082P01AtanDown ^ 2) 0 6 = q11EdgeS003G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge8 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (-947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P01AtanH0 = N3.frac (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98c322997972c876
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P01AtanH1 = N3.frac (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39b5dd791fb6525f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-947407152979490346049 : Int) * (37363726667168482195680116414268446743936322233181532203398024426768141870061413535979823156283 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-35398661906445953184077111867903333852656790258692710880416958492733206252904920002212073723196697631645459078575867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH1) = N3.frac (-35398661906445953184077111867903333852656790258692710880416958492733206252904920002212073723196697631645459078575867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-35398661906445953184077111867903333852656790258692710880416958492733206252904920002212073723196697631645459078575867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH1)) = N3.frac (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P01AtanDown ^ 2)) * q11EdgeS003G014082P01AtanH1)) = q11EdgeS003G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P01AtanDown ^ 2) 0 5 q11EdgeS003G014082P01AtanH1 q11EdgeS003G014082P01AtanH0 q11EdgeS003G014082P01AtanH1_exact hBridge33
theorem q11EdgeS003G014082P01AtanP0_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_888c06b59dd9efd1 : q11EdgeS003G014082P01AtanP1 = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP1_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP1 = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_888c06b59dd9efd1
  have hBridge2 : q11EdgeS003G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP0 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (947407152979490346049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (947407152979490346049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP0 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 0 q11EdgeS003G014082P01AtanP0 q11EdgeS003G014082P01AtanP1 q11EdgeS003G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfeaee490fd18eeb : q11EdgeS003G014082P01AtanP2 = N3.frac (897580313516703423282956422899189769910401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP2_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP2 = N3.frac (897580313516703423282956422899189769910401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bfeaee490fd18eeb
  have hBridge2 : q11EdgeS003G014082P01AtanP1 = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_888c06b59dd9efd1
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (947407152979490346049 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (897580313516703423282956422899189769910401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP1 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (897580313516703423282956422899189769910401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897580313516703423282956422899189769910401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (897580313516703423282956422899189769910401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP1 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 1 q11EdgeS003G014082P01AtanP1 q11EdgeS003G014082P01AtanP2 q11EdgeS003G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2ab247cab133ff2 : q11EdgeS003G014082P01AtanP3 = N3.frac (850374009399298346574401982972154873327662882159211363214355649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP3_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP3 = N3.frac (850374009399298346574401982972154873327662882159211363214355649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2ab247cab133ff2
  have hBridge2 : q11EdgeS003G014082P01AtanP2 = N3.frac (897580313516703423282956422899189769910401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bfeaee490fd18eeb
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897580313516703423282956422899189769910401 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (850374009399298346574401982972154873327662882159211363214355649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP2 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (850374009399298346574401982972154873327662882159211363214355649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (850374009399298346574401982972154873327662882159211363214355649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (850374009399298346574401982972154873327662882159211363214355649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP2 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 2 q11EdgeS003G014082P01AtanP2 q11EdgeS003G014082P01AtanP3 q11EdgeS003G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4444e7e6d22bdb1 : q11EdgeS003G014082P01AtanP4 = N3.frac (805650419212743610063957454894756275868909636409504324799488897401963891603567980801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP4_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP4 = N3.frac (805650419212743610063957454894756275868909636409504324799488897401963891603567980801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d4444e7e6d22bdb1
  have hBridge2 : q11EdgeS003G014082P01AtanP3 = N3.frac (850374009399298346574401982972154873327662882159211363214355649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2ab247cab133ff2
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (850374009399298346574401982972154873327662882159211363214355649 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (805650419212743610063957454894756275868909636409504324799488897401963891603567980801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP3 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (805650419212743610063957454894756275868909636409504324799488897401963891603567980801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805650419212743610063957454894756275868909636409504324799488897401963891603567980801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (805650419212743610063957454894756275868909636409504324799488897401963891603567980801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP3 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 3 q11EdgeS003G014082P01AtanP3 q11EdgeS003G014082P01AtanP4 q11EdgeS003G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_270f5a102c1b0d16 : q11EdgeS003G014082P01AtanP5 = N3.frac (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP5_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP5 = N3.frac (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_270f5a102c1b0d16
  have hBridge2 : q11EdgeS003G014082P01AtanP4 = N3.frac (805650419212743610063957454894756275868909636409504324799488897401963891603567980801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d4444e7e6d22bdb1
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805650419212743610063957454894756275868909636409504324799488897401963891603567980801 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP4 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP4 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 4 q11EdgeS003G014082P01AtanP4 q11EdgeS003G014082P01AtanP5 q11EdgeS003G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b43d5807affb0938 : q11EdgeS003G014082P01AtanP6 = N3.frac (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanP6_exact : (q11EdgeS003G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P01AtanP6 = N3.frac (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b43d5807affb0938
  have hBridge2 : q11EdgeS003G014082P01AtanP5 = N3.frac (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_270f5a102c1b0d16
  have hBridge3 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30779979743 : Int) * (-30779979743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (947407152979490346049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P01AtanDown ^ 2) = (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanDown) := pow_two q11EdgeS003G014082P01AtanDown
  have hBridge10 : (q11EdgeS003G014082P01AtanDown ^ 2) = N3.frac (947407152979490346049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (763278969963078313626104626963268709572368137502436806017022908313628282405556122968047615789867678205249 : Int) * (947407152979490346049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P01AtanP5 * (q11EdgeS003G014082P01AtanDown ^ 2)) = N3.frac (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P01AtanP5 * (q11EdgeS003G014082P01AtanDown ^ 2)) = q11EdgeS003G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P01AtanDown ^ 2) 5 q11EdgeS003G014082P01AtanP5 q11EdgeS003G014082P01AtanP6 q11EdgeS003G014082P01AtanP5_exact hBridge19
def q11EdgeS003G014082P01AtanSeries : QI := ⟨((-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647 : Rat) / (45045 * 2 ^ 494)), ((-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G014082P01AtanShifted : QI := ⟨((29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G014082P01AtanPositive : QI := ⟨((315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G014082P01AtanValue : QI := ⟨((1580361100369 : Rat) / 1099511627776), ((1580361100371 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2ca6b2f97ec0416e : q11EdgeS003G014082P01AtanSeries.lo = N3.frac (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fd4016eb76b2a69 : q11EdgeS003G014082P01AtanSeries.hi = N3.frac (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanSeries_exact : atser q11EdgeS003G014082P01AtanRatio = q11EdgeS003G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P01AtanRatio q11EdgeS003G014082P01AtanDown q11EdgeS003G014082P01AtanUp q11EdgeS003G014082P01AtanH0 q11EdgeS003G014082P01AtanP6 q11EdgeS003G014082P01AtanSeries
    q11EdgeS003G014082P01AtanDown_exact q11EdgeS003G014082P01AtanUp_exact q11EdgeS003G014082P01AtanH0_exact q11EdgeS003G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01AtanDown = N3.frac (-30779979743) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G014082P01AtanUp = N3.frac (-123119918971) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P01AtanH0 = N3.frac (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98c322997972c876
  have hBridge7 : q11EdgeS003G014082P01AtanP6 = N3.frac (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b43d5807affb0938
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30779979743 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30779979742 rfl
  have hBridge11 : q11EdgeS003G014082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-30779979743 : Int) * (8497598305000233451225102509819448030809924245501480583147135331864230914886959753032189962100317845830539915072243973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-261555903692058321238979633785341068975770708159900131225776652703260609986494978333187089860375721028525415596676609870493838939 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) = N3.frac (-261555903692058321238979633785341068975770708159900131225776652703260609986494978333187089860375721028525415596676609870493838939) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P01AtanDown) = N3.frac (30779979743) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30779979743) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30779979743 : Int) * (723135955861837952686530431652213389810804559397940593259247578790539747669375800793491443722132523625214315134027518258211201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) = N3.frac (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat)) = N3.frac (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-261555903692058321238979633785341068975770708159900131225776652703260609986494978333187089860375721028525415596676609870493838939 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) - (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat))) = N3.frac (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-261555903692058321238979633785341068975770708159900131225776652703260609986494978333187089860375721028525415596676609870493838939 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (22258110072862314290439999115208174159489926940800651736437042822594609873299718609878069964011063597945565543858985341992303410195701343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-256913869262270753606715862514046981887980482548443625061650876399726693511776655255434901602674766732484385405471204168253626182294256518492548563823657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) + (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat))) = N3.frac (-256913869262270753606715862514046981887980482548443625061650876399726693511776655255434901602674766732484385405471204168253626182294256518492548563823657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-123119918971 : Int) * 274877906944 - (-30779979743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G014082P01AtanUp - q11EdgeS003G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-256913869262270753606715862514046981887980482548443625061650876399726693511776655255434901602674766732484385405471204168253626182294256518492548563823657 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) + (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P01AtanUp - q11EdgeS003G014082P01AtanDown)) = N3.frac (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P01AtanSeries.lo = N3.frac (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ca6b2f97ec0416e
  have hBridge53 : q11EdgeS003G014082P01AtanSeries.hi = N3.frac (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fd4016eb76b2a69
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) - (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat))) = q11EdgeS003G014082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P01AtanDown * q11EdgeS003G014082P01AtanH0) + (((-q11EdgeS003G014082P01AtanDown) * q11EdgeS003G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P01AtanUp - q11EdgeS003G014082P01AtanDown)) = q11EdgeS003G014082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc1cbf18f047b9d7 : q11EdgeS003G014082P01AtanShifted.lo = N3.frac (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dce05a3cc03b5d8f : q11EdgeS003G014082P01AtanShifted.hi = N3.frac (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanShifted_exact : atanS q11EdgeS003G014082P01AtanReduced = q11EdgeS003G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P01AtanReduced q11EdgeS003G014082P01AtanRatio q11EdgeS003G014082P01AtanIndex q11EdgeS003G014082P01AtanSeries q11EdgeS003G014082P01AtanShifted
    q11EdgeS003G014082P01AtanIndex_exact q11EdgeS003G014082P01AtanRatio_exact q11EdgeS003G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P01AtanSeries.lo = N3.frac (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ca6b2f97ec0416e
  have hBridge9 : q11EdgeS003G014082P01AtanSeries.hi = N3.frac (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fd4016eb76b2a69
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-256913869262425002309520798352079731081848875195368890255350624916260202218537235901856868652641221757334982076204966937472568950714263181125204774130647 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P01AtanSeries.lo) = N3.frac (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-256913869260175364785218543321420147268696312036446199455752620910102391046362773864518548997476157076202690697587393109965353543253228286149447944334377 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P01AtanSeries.hi) = N3.frac (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P01AtanShifted.lo = N3.frac (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc1cbf18f047b9d7
  have hBridge21 : q11EdgeS003G014082P01AtanShifted.hi = N3.frac (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dce05a3cc03b5d8f
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P01AtanSeries.lo) = q11EdgeS003G014082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P01AtanSeries.hi) = q11EdgeS003G014082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cab1cc01f3621221 : q11EdgeS003G014082P01AtanPositive.lo = N3.frac (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1f4e6343926f07e : q11EdgeS003G014082P01AtanPositive.hi = N3.frac (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P01AtanPositive_exact : atanP q11EdgeS003G014082P01AtanMagnitude = q11EdgeS003G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P01AtanMagnitude q11EdgeS003G014082P01AtanReduced q11EdgeS003G014082P01AtanShifted q11EdgeS003G014082P01AtanPositive
    q11EdgeS003G014082P01AtanReduced_exact q11EdgeS003G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01AtanMagnitude = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt7 : (1 : Int) * 27175179245000000000 < (202400397130590023207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175225217885590023206 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P01AtanShifted.lo = N3.frac (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc1cbf18f047b9d7
  have hBridge24 : q11EdgeS003G014082P01AtanShifted.hi = N3.frac (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dce05a3cc03b5d8f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (29324869560411239275065312508361332209253946831473569104989309752019613814912912387598744092297079285566588938427538188643970026110798973170200649851622567698668062247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P01AtanShifted.hi) = N3.frac (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (29324869560196697121810797453796294742502531844090902906381820973306090036737028960721732507585019087018301113365910814832091512639675218079265390167924010291744340441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P01AtanShifted.lo) = N3.frac (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P01AtanPositive.lo = N3.frac (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cab1cc01f3621221
  have hBridge46 : q11EdgeS003G014082P01AtanPositive.hi = N3.frac (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1f4e6343926f07e
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P01AtanShifted.hi) = q11EdgeS003G014082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P01AtanShifted.lo) = q11EdgeS003G014082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P01AtanValue_exact : atanI q11EdgeS003G014082P01AtanArgument = q11EdgeS003G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P01AtanArgument q11EdgeS003G014082P01AtanMagnitude q11EdgeS003G014082P01AtanPositive q11EdgeS003G014082P01AtanValue
    q11EdgeS003G014082P01AtanMagnitude_exact q11EdgeS003G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01AtanArgument = N3.frac (202400397130590023207) (27175179245000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt7 : (0 : Int) * 27175179245000000000 ≤ (202400397130590023207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202400397130590023207 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P01AtanPositive.lo = N3.frac (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cab1cc01f3621221
  have hBridge10 : q11EdgeS003G014082P01AtanPositive.hi = N3.frac (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1f4e6343926f07e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1580361100369 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28249426388631293733496540369368123093826975980666462844809078865046393064803405357588676292050939534498355896699434739074681283458483452758213729717645503177601056768 rfl
  have hInt13 : (315806482662456025025116681748990400893089028515746234196818664924360203226613847067137458083616483362233213275447712246383945443591267439503746147677463070578339871193 : Int) * 1099511627776 < ((1580361100369 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191468016500406003239291033405683714784994279232370451984020179332336216271347129577285055602472491466899150528868942336433840692281424065400912798282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P01AtanPositive.lo) = N3.frac (1580361100369) 1099511627776 := root129_rdn_cert (1580361100369 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1580361100371 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44423576858943316835539344021215968831768212230019706380109328593826564905910667553207416701938062726229820567184606118581111561109057514184021434781535917718963748863 rfl
  have hInt17 : (315806482662670567179469784018000624844704381372004159584820259979138911578933876785001382715009296235455869759981956775202811489190233079972224017239861165576059225639 : Int) * 1099511627776 ≤ (1580361100371 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175293866030093980137248229753835869047053042983017208448719929603556044430239867381666315192585368275167685858383770956927410414630850003975105093218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G014082P01AtanPositive.hi) = N3.frac (1580361100371) 1099511627776 := root129_rup_cert (1580361100371 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P01AtanValue.lo = N3.frac (1580361100369) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P01AtanValue.hi = N3.frac (1580361100371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580361100369 : Int) * 1099511627776 = (1580361100369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P01AtanPositive.lo) = q11EdgeS003G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580361100371 : Int) * 1099511627776 = (1580361100371 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P01AtanPositive.hi) = q11EdgeS003G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P01 : EV := ⟨⟨((-234792673627 : Rat) / 1099511627776), ((-234792673623 : Rat) / 1099511627776)⟩, ⟨((96210955169 : Rat) / 137438953472), ((769687641353 : Rat) / 1099511627776)⟩, ⟨((1580361100369 : Rat) / 1099511627776), ((1580361100371 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P01AtU_exact : edge q11EdgeS003G014082P01U q11EdgeS003G014082Y = q11EdgeS003G014082P01 := by
  refine q11Edge082_exact q11EdgeS003G014082P01U q11EdgeS003G014082Y q11EdgeS003G014082P01LogArgument q11EdgeS003G014082P01AtanArgument q11EdgeS003G014082P01LogValue q11EdgeS003G014082P01AtanValue q11EdgeS003G014082P01
    q11EdgeS003G014082P01LogArgument_exact q11EdgeS003G014082P01AtanArgument_exact q11EdgeS003G014082P01LogValue_exact q11EdgeS003G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P01U = N3.frac (202400397130590023207) (101408230901389902500) := rfl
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
  have hInt17 : 0 < (101408230901389902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101408230901389902499 rfl
  have hInt18 : (0 : Int) * 101408230901389902500 ≤ (202400397130590023207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202400397130590023207 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P01LogValue.lo = N3.frac (96210955169) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G014082P01LogValue.hi = N3.frac (769687641353) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (96210955169 : Int) * (137438953472 : Int) = (96210955169 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) = N3.frac (96210955169) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (769687641353 : Int) * (1099511627776 : Int) = (769687641353 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) = N3.frac (769687641353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P01AtanValue.lo = N3.frac (1580361100369) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P01AtanValue.hi = N3.frac (1580361100371) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((96210955169 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-41227998303 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-41227998303) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202400397130590023207 : Int) * (-41227998303 : Int) * (13937441128533959429828116480000 : Int) = (-8344563229426491546166926617721 : Int) * 101408230901389902500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-8344563229426491546166926617721) (13937441128533959429828116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1580361100369 : Int) * (348436028213348985745702912 : Int) = (134208113044853158254390625 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.lo) = N3.frac (134208113044853158254390625) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8344563229426491546166926617721 : Int) * 348436028213348985745702912 + (134208113044853158254390625 : Int) * 13937441128533959429828116480000) * (13937441128533959429828116480000 : Int) = (-2976238707632365215991301617721 : Int) * 13937441128533959429828116480000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.lo)) = N3.frac (-2976238707632365215991301617721) (13937441128533959429828116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((769687641353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-329823986423 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-329823986423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202400397130590023207 : Int) * (-329823986423 : Int) * (111499529028271675438624931840000 : Int) = (-66756505835209531972204822918561 : Int) * 101408230901389902500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-66756505835209531972204822918561) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1580361100371 : Int) * (348436028213348985745702912 : Int) = (134208113045023003124671875 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.hi) = N3.frac (134208113045023003124671875) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66756505835209531972204822918561 : Int) * 348436028213348985745702912 + (134208113045023003124671875 : Int) * 111499529028271675438624931840000) * (111499529028271675438624931840000 : Int) = (-23809909660802170972309822918561 : Int) * 111499529028271675438624931840000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.hi)) = N3.frac (-23809909660802170972309822918561) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13937441128533959429828116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-234792673627 : Int) * 13937441128533959429828116480000 ≤ (-2976238707632365215991301617721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8600059778174094239381275541504 rfl
  have hInt80 : (-2976238707632365215991301617721 : Int) * 1099511627776 < ((-234792673627 : Int)+1) * 13937441128533959429828116480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5337381350359865190446840938495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.lo))) = N3.frac (-234792673627) 1099511627776 := root129_rdn_cert (-234792673627 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (111499529028271675438624931840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-234792673623 : Int)-1) * 111499529028271675438624931840000 < (-23809909660802170972309822918561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16602332385690645077049594609663 rfl
  have hInt84 : (-23809909660802170972309822918561 : Int) * 1099511627776 ≤ (-234792673623 : Int) * 111499529028271675438624931840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94897196642581030361575337230336 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.hi))) = N3.frac (-234792673623) 1099511627776 := root129_rup_cert (-234792673623 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P01.g.lo = N3.frac (-234792673627) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-234792673627 : Int) * 1099511627776 = (-234792673627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.lo))) = q11EdgeS003G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P01.g.hi = N3.frac (-234792673623) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-234792673623 : Int) * 1099511627776 = (-234792673623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P01AtanValue.hi))) = q11EdgeS003G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P01.l.lo = N3.frac (96210955169) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (96210955169 : Int) * 137438953472 = (96210955169 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.lo) = q11EdgeS003G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P01.l.hi = N3.frac (769687641353) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (769687641353 : Int) * 1099511627776 = (769687641353 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P01LogValue.hi) = q11EdgeS003G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P01.a.lo = N3.frac (1580361100369) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1580361100369 : Int) * 1099511627776 = (1580361100369 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P01AtanValue.lo = q11EdgeS003G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P01.a.hi = N3.frac (1580361100371) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1580361100371 : Int) * 1099511627776 = (1580361100371 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P01AtanValue.hi = q11EdgeS003G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P01_exact : edge (q11EdgeS003G014082X - pinnedEdge 1) q11EdgeS003G014082Y = q11EdgeS003G014082P01 := by
  rw [q11EdgeS003G014082P01U_exact]
  exact q11EdgeS003G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
