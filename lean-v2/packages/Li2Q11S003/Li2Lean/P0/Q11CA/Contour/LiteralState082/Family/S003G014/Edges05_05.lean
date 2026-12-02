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
def q11EdgeS003G014082P05U : Rat := ((151696281679895071957 : Rat) / 101408230901389902500)
def q11EdgeS003G014082P05LogArgument : Rat := ((23750252242503948004490892705414207809849 : Rat) / 10283629294549609917298906328959506250000)
def q11EdgeS003G014082P05AtanArgument : Rat := ((151696281679895071957 : Rat) / 27175179245000000000)
theorem q11EdgeS003G014082P05U_exact : q11EdgeS003G014082X - pinnedEdge 5 = q11EdgeS003G014082P05U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (28 : Int) * 202816461802779805000) * (101408230901389902500 : Int) = (151696281679895071957 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 5) = N3.frac (151696281679895071957) (101408230901389902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P05U = N3.frac (151696281679895071957) (101408230901389902500) := rfl
  have hInt9 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (151696281679895071957 : Int) * 101408230901389902500 = (151696281679895071957 : Int) * 101408230901389902500 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 5) = q11EdgeS003G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P05LogArgument_exact : q11EdgeS003G014082P05U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P05LogArgument := by
  have hBridge1 : q11EdgeS003G014082P05U = N3.frac (151696281679895071957) (101408230901389902500) := rfl
  have hInt2 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151696281679895071957 : Int) * (151696281679895071957 : Int) * (10283629294549609917298906328959506250000 : Int) = (23011761875506069234465892705414207809849 : Int) * 101408230901389902500 * 101408230901389902500 := rfl
  have hBridge6 : (q11EdgeS003G014082P05U * q11EdgeS003G014082P05U) = N3.frac (23011761875506069234465892705414207809849) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05U ^ 2) = (q11EdgeS003G014082P05U * q11EdgeS003G014082P05U) := pow_two q11EdgeS003G014082P05U
  have hBridge8 : (q11EdgeS003G014082P05U ^ 2) = N3.frac (23011761875506069234465892705414207809849) (10283629294549609917298906328959506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23011761875506069234465892705414207809849 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 10283629294549609917298906328959506250000) * (10283629294549609917298906328959506250000 : Int) = (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P05U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P05LogArgument = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := rfl
  have hInt23 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 = (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P05U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P05AtanArgument_exact : q11EdgeS003G014082P05U / q11EdgeS003G014082Y = q11EdgeS003G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P05U = N3.frac (151696281679895071957) (101408230901389902500) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151696281679895071957 : Int) * 40563292360555961 * (27175179245000000000 : Int) = (151696281679895071957 : Int) * 101408230901389902500 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P05U / q11EdgeS003G014082Y) = N3.frac (151696281679895071957) (27175179245000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P05AtanArgument = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hInt10 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151696281679895071957 : Int) * 27175179245000000000 = (151696281679895071957 : Int) * 27175179245000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P05U / q11EdgeS003G014082Y) = q11EdgeS003G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P05LogK : Int := 1
def q11EdgeS003G014082P05LogDown : Rat := ((634836149653 : Rat) / 549755813888)
def q11EdgeS003G014082P05LogUp : Rat := ((1269672299307 : Rat) / 1099511627776)
def q11EdgeS003G014082P05LogY : Rat := ((85080335765 : Rat) / 1184591963541)
theorem q11EdgeS003G014082P05LogK_exact : logRed q11EdgeS003G014082P05LogArgument = q11EdgeS003G014082P05LogK := by
  have hBridge1 : q11EdgeS003G014082P05LogArgument = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := rfl
  have hInt2 : (10283629294549609917298906328959506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2261318151699695148943402132928098957351 : Int) * 23750252242503948004490892705414207809849 + (5222560534332520108888964699504692977867 : Int) * 10283629294549609917298906328959506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P05LogArgument.num = (23750252242503948004490892705414207809849 : Int) ∧ q11EdgeS003G014082P05LogArgument.den = (10283629294549609917298906328959506250000 : Nat) := N3.canonical hInt2 (-2261318151699695148943402132928098957351) (5222560534332520108888964699504692977867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23750252242503948004490892705414207809849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23750252242503948004490892705414207809849 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23750252242503948004490892705414207809849 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (23750252242503948004490892705414207809849 : Int) * 1 * (41134517178198439669195625315838025000000 : Int) = (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P05LogArgument / pow2z (2 : Int)) = N3.frac (23750252242503948004490892705414207809849) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (23750252242503948004490892705414207809849 : Int) * 3 ≤ (4 : Int) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93287311985281914663309823147109476570453 rfl
  have hBridge42 : (q11EdgeS003G014082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23750252242503948004490892705414207809849 : Int) * 3 < (2 : Int) * 41134517178198439669195625315838025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11018277628885035324918572515433426570452 rfl
  have hBridge46 : (q11EdgeS003G014082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23750252242503948004490892705414207809849 : Int) - (Nat.log2 10283629294549609917298906328959506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G014082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS003G014082P05LogDown_exact : rdn (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK) = q11EdgeS003G014082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogArgument = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := rfl
  have hInt10 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20567258589099219834597812657919012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23750252242503948004490892705414207809849 : Int) * 1 * (20567258589099219834597812657919012500000 : Int) = (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK) = N3.frac (23750252242503948004490892705414207809849) (20567258589099219834597812657919012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20567258589099219834597812657919012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269672299306 : Int) * 20567258589099219834597812657919012500000 ≤ (23750252242503948004490892705414207809849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3426249759682589559076247316650549765824 rfl
  have hInt18 : (23750252242503948004490892705414207809849 : Int) * 1099511627776 < ((1269672299306 : Int)+1) * 20567258589099219834597812657919012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17141008829416630275521565341268462734175 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK)) = N3.frac (1269672299306) 1099511627776 := root129_rdn_cert (1269672299306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P05LogDown = N3.frac (634836149653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269672299306 : Int) * 549755813888 = (634836149653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK)) = q11EdgeS003G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P05LogUp_exact : rup (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK) = q11EdgeS003G014082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogArgument = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := rfl
  have hInt10 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20567258589099219834597812657919012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23750252242503948004490892705414207809849 : Int) * 1 * (20567258589099219834597812657919012500000 : Int) = (23750252242503948004490892705414207809849 : Int) * 10283629294549609917298906328959506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK) = N3.frac (23750252242503948004490892705414207809849) (20567258589099219834597812657919012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20567258589099219834597812657919012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269672299307 : Int)-1) * 20567258589099219834597812657919012500000 < (23750252242503948004490892705414207809849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3426249759682589559076247316650549765823 rfl
  have hInt18 : (23750252242503948004490892705414207809849 : Int) * 1099511627776 ≤ (1269672299307 : Int) * 20567258589099219834597812657919012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17141008829416630275521565341268462734176 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK)) = N3.frac (1269672299307) 1099511627776 := root129_rup_cert (1269672299307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P05LogUp = N3.frac (1269672299307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269672299307 : Int) * 1099511627776 = (1269672299307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P05LogArgument / pow2z q11EdgeS003G014082P05LogK)) = q11EdgeS003G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P05LogY_exact : logCoordinate q11EdgeS003G014082P05LogDown = q11EdgeS003G014082P05LogY := by
  have hBridge1 : q11EdgeS003G014082P05LogDown = N3.frac (634836149653) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((634836149653 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (85080335765 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P05LogDown - (1 : Rat)) = N3.frac (85080335765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((634836149653 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1184591963541 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P05LogDown + (1 : Rat)) = N3.frac (1184591963541) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85080335765 : Int) * 549755813888 * (1184591963541 : Int) = (85080335765 : Int) * 549755813888 * (1184591963541 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P05LogDown - (1 : Rat)) / (q11EdgeS003G014082P05LogDown + (1 : Rat))) = N3.frac (85080335765) (1184591963541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P05LogDown = ((q11EdgeS003G014082P05LogDown - (1 : Rat)) / (q11EdgeS003G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P05LogDown = N3.frac (85080335765) (1184591963541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt23 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85080335765 : Int) * 1184591963541 = (85080335765 : Int) * 1184591963541 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P05LogDown = q11EdgeS003G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P05LogH0 : Rat := ((19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412 : Rat) / 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137)
def q11EdgeS003G014082P05LogH1 : Rat := ((4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899 : Rat) / 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777)
def q11EdgeS003G014082P05LogH2 : Rat := ((10169224044082108012875397069255732687925855819127656471987622175943386592 : Rat) / 50658710027687121333412420004593002709624105010213575151222917340593646085)
def q11EdgeS003G014082P05LogH3 : Rat := ((1035606596969879404742044732309002419783756884651 : Rat) / 7220155622485943619823339224540309750795120152457)
def q11EdgeS003G014082P05LogH4 : Rat := ((574110640472226179594908 : Rat) / 5145279773648380201948497)
def q11EdgeS003G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P05LogP1 : Rat := ((7238663533885138135225 : Rat) / 1403258120085921873258681)
def q11EdgeS003G014082P05LogP2 : Rat := ((52398249756798476372025130018279590385800625 : Rat) / 1969133351587075532679092515783720841125941859761)
def q11EdgeS003G014082P05LogP3 : Rat := ((379293299753942938822926863164959641265090551992872528531139515625 : Rat) / 2763202365146570254549768363886891056888587546011649553703068218577835241)
def q11EdgeS003G014082P05LogP4 : Rat := ((2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625 : Rat) / 3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121)
def q11EdgeS003G014082P05LogP5 : Rat := ((19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625 : Rat) / 5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401)
def q11EdgeS003G014082P05LogP6 : Rat := ((143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625 : Rat) / 7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081)
theorem q11EdgeS003G014082P05LogH6_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 6 0 = q11EdgeS003G014082P05LogH6 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P05LogH5_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 5 1 = q11EdgeS003G014082P05LogH5 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1403258120085921873258681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH6)) = q11EdgeS003G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 5 0 q11EdgeS003G014082P05LogH6 q11EdgeS003G014082P05LogH5 q11EdgeS003G014082P05LogH6_exact hBridge32
theorem q11EdgeS003G014082P05LogH4_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 4 2 = q11EdgeS003G014082P05LogH4 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH4 = N3.frac (574110640472226179594908) (5145279773648380201948497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15435839320945140605845491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (1 : Int) * (15435839320945140605845491 : Int) = (7238663533885138135225 : Int) * 1403258120085921873258681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH5) = N3.frac (7238663533885138135225) (15435839320945140605845491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15435839320945140605845491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5145279773648380201948497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15435839320945140605845491 + (7238663533885138135225 : Int) * 9) * (5145279773648380201948497 : Int) = (574110640472226179594908 : Int) * 9 * 15435839320945140605845491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH5)) = N3.frac (574110640472226179594908) (5145279773648380201948497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5145279773648380201948497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5145279773648380201948497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (574110640472226179594908 : Int) * 5145279773648380201948497 = (574110640472226179594908 : Int) * 5145279773648380201948497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH5)) = q11EdgeS003G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 4 1 q11EdgeS003G014082P05LogH5 q11EdgeS003G014082P05LogH4 q11EdgeS003G014082P05LogH5_exact hBridge32
theorem q11EdgeS003G014082P05LogH3_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 3 3 = q11EdgeS003G014082P05LogH3 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH3 = N3.frac (1035606596969879404742044732309002419783756884651) (7220155622485943619823339224540309750795120152457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH4 = N3.frac (574110640472226179594908) (5145279773648380201948497) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5145279773648380201948497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (574110640472226179594908 : Int) * (7220155622485943619823339224540309750795120152457 : Int) = (4155793757601744767281985946101026813025434300 : Int) * 1403258120085921873258681 * 5145279773648380201948497 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH4) = N3.frac (4155793757601744767281985946101026813025434300) (7220155622485943619823339224540309750795120152457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7220155622485943619823339224540309750795120152457 + (4155793757601744767281985946101026813025434300 : Int) * 7) * (7220155622485943619823339224540309750795120152457 : Int) = (1035606596969879404742044732309002419783756884651 : Int) * 7 * 7220155622485943619823339224540309750795120152457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH4)) = N3.frac (1035606596969879404742044732309002419783756884651) (7220155622485943619823339224540309750795120152457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1035606596969879404742044732309002419783756884651 : Int) * 7220155622485943619823339224540309750795120152457 = (1035606596969879404742044732309002419783756884651 : Int) * 7220155622485943619823339224540309750795120152457 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH4)) = q11EdgeS003G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 3 2 q11EdgeS003G014082P05LogH4 q11EdgeS003G014082P05LogH3 q11EdgeS003G014082P05LogH4_exact hBridge32
theorem q11EdgeS003G014082P05LogH2_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 2 4 = q11EdgeS003G014082P05LogH2 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH2 = N3.frac (10169224044082108012875397069255732687925855819127656471987622175943386592) (50658710027687121333412420004593002709624105010213575151222917340593646085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH3 = N3.frac (1035606596969879404742044732309002419783756884651) (7220155622485943619823339224540309750795120152457) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7220155622485943619823339224540309750795120152457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10131742005537424266682484000918600541924821002042715030244583468118729217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (1035606596969879404742044732309002419783756884651 : Int) * (10131742005537424266682484000918600541924821002042715030244583468118729217 : Int) = (7496407708936749238582613667426429200206963416988288348607741564931475 : Int) * 1403258120085921873258681 * 7220155622485943619823339224540309750795120152457 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH3) = N3.frac (7496407708936749238582613667426429200206963416988288348607741564931475) (10131742005537424266682484000918600541924821002042715030244583468118729217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10131742005537424266682484000918600541924821002042715030244583468118729217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50658710027687121333412420004593002709624105010213575151222917340593646085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10131742005537424266682484000918600541924821002042715030244583468118729217 + (7496407708936749238582613667426429200206963416988288348607741564931475 : Int) * 5) * (50658710027687121333412420004593002709624105010213575151222917340593646085 : Int) = (10169224044082108012875397069255732687925855819127656471987622175943386592 : Int) * 5 * 10131742005537424266682484000918600541924821002042715030244583468118729217 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH3)) = N3.frac (10169224044082108012875397069255732687925855819127656471987622175943386592) (50658710027687121333412420004593002709624105010213575151222917340593646085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50658710027687121333412420004593002709624105010213575151222917340593646085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50658710027687121333412420004593002709624105010213575151222917340593646085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10169224044082108012875397069255732687925855819127656471987622175943386592 : Int) * 50658710027687121333412420004593002709624105010213575151222917340593646085 = (10169224044082108012875397069255732687925855819127656471987622175943386592 : Int) * 50658710027687121333412420004593002709624105010213575151222917340593646085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH3)) = q11EdgeS003G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 2 3 q11EdgeS003G014082P05LogH3 q11EdgeS003G014082P05LogH2 q11EdgeS003G014082P05LogH3_exact hBridge32
theorem q11EdgeS003G014082P05LogH1_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 1 5 = q11EdgeS003G014082P05LogH1 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH1 = N3.frac (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899) (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH2 = N3.frac (10169224044082108012875397069255732687925855819127656471987622175943386592) (50658710027687121333412420004593002709624105010213575151222917340593646085) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50658710027687121333412420004593002709624105010213575151222917340593646085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (10169224044082108012875397069255732687925855819127656471987622175943386592 : Int) * (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) = (14722318251161021547526460304284021382289482267153395933666621081644605747625587119842829580640 : Int) * 1403258120085921873258681 * 50658710027687121333412420004593002709624105010213575151222917340593646085 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH2) = N3.frac (14722318251161021547526460304284021382289482267153395933666621081644605747625587119842829580640) (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 + (14722318251161021547526460304284021382289482267153395933666621081644605747625587119842829580640 : Int) * 3) * (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) = (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899 : Int) * 3 * 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH2)) = N3.frac (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899) (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899 : Int) * 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 = (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899 : Int) * 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH2)) = q11EdgeS003G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 1 4 q11EdgeS003G014082P05LogH2 q11EdgeS003G014082P05LogH1 q11EdgeS003G014082P05LogH2_exact hBridge32
theorem q11EdgeS003G014082P05LogH0_exact : hsum (q11EdgeS003G014082P05LogY ^ 2) 0 6 = q11EdgeS003G014082P05LogH0 := by
  have hBridge1 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt2 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge6 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge8 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P05LogH0 = N3.frac (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412) (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P05LogH1 = N3.frac (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899) (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777) := rfl
  have hInt19 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7238663533885138135225 : Int) * (4753872064879832294413087178431800900673475156802352264436219574644526513834554966060137640774899 : Int) * (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) = (34411680360800885511329688767251674478174120846987239472106833996596736993995311918812159172064148649620492024847717275 : Int) * 1403258120085921873258681 * 14217449239886013818596682154382550637873557023605596605507658860688645724260788136820884433582777 := rfl
  have hBridge23 : ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH1) = N3.frac (34411680360800885511329688767251674478174120846987239472106833996596736993995311918812159172064148649620492024847717275) (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 + (34411680360800885511329688767251674478174120846987239472106833996596736993995311918812159172064148649620492024847717275 : Int) * 1) * (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) = (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412 : Int) * 1 * 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH1)) = N3.frac (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412) (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412 : Int) * 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 = (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412 : Int) * 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P05LogY ^ 2) * q11EdgeS003G014082P05LogH1)) = q11EdgeS003G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 0 5 q11EdgeS003G014082P05LogH1 q11EdgeS003G014082P05LogH0 q11EdgeS003G014082P05LogH1_exact hBridge32
theorem q11EdgeS003G014082P05LogP0_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P05LogP0 := by
  have hBridge1 : q11EdgeS003G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P05LogP1_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P05LogP1 := by
  have hBridge1 : q11EdgeS003G014082P05LogP1 = N3.frac (7238663533885138135225) (1403258120085921873258681) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7238663533885138135225 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP0 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7238663533885138135225 : Int) * 1403258120085921873258681 = (7238663533885138135225 : Int) * 1403258120085921873258681 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP0 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 0 q11EdgeS003G014082P05LogP0 q11EdgeS003G014082P05LogP1 q11EdgeS003G014082P05LogP0_exact hBridge19
theorem q11EdgeS003G014082P05LogP2_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P05LogP2 := by
  have hBridge1 : q11EdgeS003G014082P05LogP2 = N3.frac (52398249756798476372025130018279590385800625) (1969133351587075532679092515783720841125941859761) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP1 = N3.frac (7238663533885138135225) (1403258120085921873258681) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1969133351587075532679092515783720841125941859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7238663533885138135225 : Int) * (7238663533885138135225 : Int) * (1969133351587075532679092515783720841125941859761 : Int) = (52398249756798476372025130018279590385800625 : Int) * 1403258120085921873258681 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP1 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (52398249756798476372025130018279590385800625) (1969133351587075532679092515783720841125941859761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1969133351587075532679092515783720841125941859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969133351587075532679092515783720841125941859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52398249756798476372025130018279590385800625 : Int) * 1969133351587075532679092515783720841125941859761 = (52398249756798476372025130018279590385800625 : Int) * 1969133351587075532679092515783720841125941859761 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP1 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 1 q11EdgeS003G014082P05LogP1 q11EdgeS003G014082P05LogP2 q11EdgeS003G014082P05LogP1_exact hBridge19
theorem q11EdgeS003G014082P05LogP3_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P05LogP3 := by
  have hBridge1 : q11EdgeS003G014082P05LogP3 = N3.frac (379293299753942938822926863164959641265090551992872528531139515625) (2763202365146570254549768363886891056888587546011649553703068218577835241) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP2 = N3.frac (52398249756798476372025130018279590385800625) (1969133351587075532679092515783720841125941859761) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (1969133351587075532679092515783720841125941859761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2763202365146570254549768363886891056888587546011649553703068218577835241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52398249756798476372025130018279590385800625 : Int) * (7238663533885138135225 : Int) * (2763202365146570254549768363886891056888587546011649553703068218577835241 : Int) = (379293299753942938822926863164959641265090551992872528531139515625 : Int) * 1969133351587075532679092515783720841125941859761 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP2 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (379293299753942938822926863164959641265090551992872528531139515625) (2763202365146570254549768363886891056888587546011649553703068218577835241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2763202365146570254549768363886891056888587546011649553703068218577835241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2763202365146570254549768363886891056888587546011649553703068218577835241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379293299753942938822926863164959641265090551992872528531139515625 : Int) * 2763202365146570254549768363886891056888587546011649553703068218577835241 = (379293299753942938822926863164959641265090551992872528531139515625 : Int) * 2763202365146570254549768363886891056888587546011649553703068218577835241 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP2 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 2 q11EdgeS003G014082P05LogP2 q11EdgeS003G014082P05LogP3 q11EdgeS003G014082P05LogP2_exact hBridge19
theorem q11EdgeS003G014082P05LogP4_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P05LogP4 := by
  have hBridge1 : q11EdgeS003G014082P05LogP4 = N3.frac (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625) (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP3 = N3.frac (379293299753942938822926863164959641265090551992872528531139515625) (2763202365146570254549768363886891056888587546011649553703068218577835241) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (2763202365146570254549768363886891056888587546011649553703068218577835241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379293299753942938822926863164959641265090551992872528531139515625 : Int) * (7238663533885138135225 : Int) * (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 : Int) = (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625 : Int) * 2763202365146570254549768363886891056888587546011649553703068218577835241 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP3 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625) (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625 : Int) * 3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 = (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625 : Int) * 3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP3 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 3 q11EdgeS003G014082P05LogP3 q11EdgeS003G014082P05LogP4 q11EdgeS003G014082P05LogP3_exact hBridge19
theorem q11EdgeS003G014082P05LogP5_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P05LogP5 := by
  have hBridge1 : q11EdgeS003G014082P05LogP5 = N3.frac (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625) (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP4 = N3.frac (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625) (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2745576577575831588267912632929056058780764083085414059277598764085154642329622250390625 : Int) * (7238663533885138135225 : Int) * (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 : Int) = (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625 : Int) * 3877486156332549223253640587558877446692788279165162710592997871096903379343851310042059390977121 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP4 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625) (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625 : Int) * 5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 = (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625 : Int) * 5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP4 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 4 q11EdgeS003G014082P05LogP4 q11EdgeS003G014082P05LogP5 q11EdgeS003G014082P05LogP4_exact hBridge19
theorem q11EdgeS003G014082P05LogP6_exact : (q11EdgeS003G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P05LogP6 := by
  have hBridge1 : q11EdgeS003G014082P05LogP6 = N3.frac (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625) (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081) := rfl
  have hBridge2 : q11EdgeS003G014082P05LogP5 = N3.frac (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625) (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401) := rfl
  have hBridge3 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hInt4 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge8 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge10 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge9.trans hBridge8
  have hInt11 : (5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19874305051587332192137318933081683244423066019695262382701134862215050396755193232785405881067550840322265625 : Int) * (7238663533885138135225 : Int) * (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 : Int) = (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625 : Int) * 5441113934394399991917059410586473874128876547006961396087089099046073746828265408035628660575264029855503501784985637401 * 1403258120085921873258681 := rfl
  have hBridge15 : (q11EdgeS003G014082P05LogP5 * (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625) (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625 : Int) * 7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 = (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625 : Int) * 7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 := rfl
  have hBridge19 : (q11EdgeS003G014082P05LogP5 * (q11EdgeS003G014082P05LogY ^ 2)) = q11EdgeS003G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05LogY ^ 2) 5 q11EdgeS003G014082P05LogP5 q11EdgeS003G014082P05LogP6 q11EdgeS003G014082P05LogP5_exact hBridge19
def q11EdgeS003G014082P05LogPositive : QI := ⟨((460167556551 : Rat) / 549755813888), ((57520944569 : Rat) / 68719476736)⟩
theorem q11EdgeS003G014082P05LogPositive_exact : logPos q11EdgeS003G014082P05LogArgument q11EdgeS003G014082P05LogK = q11EdgeS003G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P05LogArgument q11EdgeS003G014082P05LogK q11EdgeS003G014082P05LogDown q11EdgeS003G014082P05LogUp q11EdgeS003G014082P05LogY q11EdgeS003G014082P05LogH0 q11EdgeS003G014082P05LogP6 q11EdgeS003G014082P05LogPositive
    q11EdgeS003G014082P05LogDown_exact q11EdgeS003G014082P05LogUp_exact q11EdgeS003G014082P05LogY_exact q11EdgeS003G014082P05LogH0_exact q11EdgeS003G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05LogDown = N3.frac (634836149653) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082P05LogUp = N3.frac (1269672299307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P05LogY = N3.frac (85080335765) (1184591963541) := rfl
  have hBridge7 : q11EdgeS003G014082P05LogH0 = N3.frac (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412) (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137) := rfl
  have hBridge8 : q11EdgeS003G014082P05LogP6 = N3.frac (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625) (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (634836149653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634836149652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1184591963541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184591963540 rfl
  have hInt15 : (0 : Int) * 1184591963541 ≤ (85080335765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85080335765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85080335765 : Int) * (19985162773140267522540547527584322546284054793205845691791433530498867142030968474716117247948032258119799998569795054412 : Int) * (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) = (1700344359056952484259674489473814761587907134871610992218393869125522984396120741856977168512526341791883731472964683016609404645180 : Int) * 1184591963541 * 19950751092779466637029217838817070871805880672358858452319326696502270405036973162797305088775968109470179506544947337137 := rfl
  have hBridge21 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0) = N3.frac (1700344359056952484259674489473814761587907134871610992218393869125522984396120741856977168512526341791883731472964683016609404645180) (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1700344359056952484259674489473814761587907134871610992218393869125522984396120741856977168512526341791883731472964683016609404645180 : Int) * (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) = (3400688718113904968519348978947629523175814269743221984436787738251045968792241483713954337025052683583767462945929366033218809290360 : Int) * 1 * 23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) = N3.frac (3400688718113904968519348978947629523175814269743221984436787738251045968792241483713954337025052683583767462945929366033218809290360) (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9044699987642919015655535177064036419892510533041603626975697283772197802189020052053636739624789886102957519239917806545897472254536991582478029273579694821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85080335765 : Int) * (143863407238234410616236168532069885699221381290392316120175522633022237721181265803645385694789628871627170230687685058359619140625 : Int) * (9044699987642919015655535177064036419892510533041603626975697283772197802189020052053636739624789886102957519239917806545897472254536991582478029273579694821 : Int) = (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 1184591963541 * 7635287310751599773042626746107659815558166650185719240123886586646692586764713144195058943359776110303830116029198244504805256708834641741528081 := rfl
  have hBridge31 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) = N3.frac (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125) (9044699987642919015655535177064036419892510533041603626975697283772197802189020052053636739624789886102957519239917806545897472254536991582478029273579694821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1184591963541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85080335765 : Int) * (85080335765 : Int) * (1403258120085921873258681 : Int) = (7238663533885138135225 : Int) * 1184591963541 * 1184591963541 := rfl
  have hBridge36 : (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) = N3.frac (7238663533885138135225) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082P05LogY ^ 2) = (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogY) := pow_two q11EdgeS003G014082P05LogY
  have hBridge38 : (q11EdgeS003G014082P05LogY ^ 2) = N3.frac (7238663533885138135225) (1403258120085921873258681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1403258120085921873258681 - (7238663533885138135225 : Int) * 1) * (1403258120085921873258681 : Int) = (1396019456552036735123456 : Int) * 1 * 1403258120085921873258681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2)) = N3.frac (1396019456552036735123456) (1403258120085921873258681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9044699987642919015655535177064036419892510533041603626975697283772197802189020052053636739624789886102957519239917806545897472254536991582478029273579694821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1403258120085921873258681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8998043182997831113132185067577649467738927072175104987491553952044904649103788951653926136317138246695333229276580606931082589048054423176035544622585348096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1396019456552036735123456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 1403258120085921873258681 * (8998043182997831113132185067577649467738927072175104987491553952044904649103788951653926136317138246695333229276580606931082589048054423176035544622585348096 : Int) = (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 9044699987642919015655535177064036419892510533041603626975697283772197802189020052053636739624789886102957519239917806545897472254536991582478029273579694821 * (1396019456552036735123456 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))) = N3.frac (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125) (8998043182997831113132185067577649467738927072175104987491553952044904649103788951653926136317138246695333229276580606931082589048054423176035544622585348096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8998043182997831113132185067577649467738927072175104987491553952044904649103788951653926136317138246695333229276580606931082589048054423176035544622585348096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * (4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 : Int) = (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 1 * 8998043182997831113132185067577649467738927072175104987491553952044904649103788951653926136317138246695333229276580606931082589048054423176035544622585348096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2)))) = N3.frac (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125) (4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G014082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G014082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1269672299307 : Int) * 549755813888 - (634836149653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269672299306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (634836149653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1269672299306 : Int) = (1 : Int) * 1099511627776 * (634836149653 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) / q11EdgeS003G014082P05LogDown) = N3.frac (1) (1269672299306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3400688718113904968519348978947629523175814269743221984436787738251045968792241483713954337025052683583767462945929366033218809290360 : Int) * 4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 - (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117) * (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) = (7121141424245889446543360970489680930044624570105264773677891855502764986399542169835751782204148024225876279075128880943835026190052399207409973188254541865 : Int) * 23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 * 4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) = N3.frac (7121141424245889446543360970489680930044624570105264773677891855502764986399542169835751782204148024225876279075128880943835026190052399207409973188254541865) (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7121141424245889446543360970489680930044624570105264773677891855502764986399542169835751782204148024225876279075128880943835026190052399207409973188254541865 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) * (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Int) = (19752725062336728123157652977756097438846870428158209940273310220513515183572134976433239758963627002435090264263339423600074280262201865136148840236491616562983693496503613 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogK : Rat) * L2.lo)) = N3.frac (19752725062336728123157652977756097438846870428158209940273310220513515183572134976433239758963627002435090264263339423600074280262201865136148840236491616562983693496503613) (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3400688718113904968519348978947629523175814269743221984436787738251045968792241483713954337025052683583767462945929366033218809290360 : Int) * 4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 + (12239946992125915001006253779245633045734926919253667224080555556351888862029750547001861975905629435437777725123720751615810016601895751953125 : Int) * 23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117) * (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) = (7121141424246158725377187740619703067627767974032270942070115436181694758621781911390716436716182065189346202922708512053787748046587947027775214894797510615 : Int) * 23633499411113379850845141098671738432742684882260321418218235536952685475867281415621380687296355383050477578843817626871558139322117 * 4499021591498915556566092533788824733869463536087552493745776976022452324551894475826963068158569123347666614638290303465541294524027211588017772311292674048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) = N3.frac (7121141424246158725377187740619703067627767974032270942070115436181694758621781911390716436716182065189346202922708512053787748046587947027775214894797510615) (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269672299306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7121141424246158725377187740619703067627767974032270942070115436181694758621781911390716436716182065189346202922708512053787748046587947027775214894797510615 : Int) * 1269672299306 + (1 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) * (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) = (7121141424285136686488522355176146679395819414265779854896691445544777892147044036300114518348126672000342880950303527958420883995081389460140438878599993303 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 * 1269672299306 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) / q11EdgeS003G014082P05LogDown)) = N3.frac (7121141424285136686488522355176146679395819414265779854896691445544777892147044036300114518348126672000342880950303527958420883995081389460140438878599993303) (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7121141424285136686488522355176146679395819414265779854896691445544777892147044036300114518348126672000342880950303527958420883995081389460140438878599993303 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528) * (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Int) = (19752725062355442665544018211269430673859602868168372366883953459028880776137054168366208714820927516183527762177138188482834419043773340923717609658121403419381415500165827 : Int) * 49489237506488071122227017871677072072564098896963077431203546736246975570070839234096593749744260356824332761021193338120954239764299327468195495424219414528 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) / q11EdgeS003G014082P05LogDown)) + ((q11EdgeS003G014082P05LogK : Rat) * L2.hi)) = N3.frac (19752725062355442665544018211269430673859602868168372366883953459028880776137054168366208714820927516183527762177138188482834419043773340923717609658121403419381415500165827) (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (920335113102 : Int) * 23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 ≤ (19752725062336728123157652977756097438846870428158209940273310220513515183572134976433239758963627002435090264263339423600074280262201865136148840236491616562983693496503613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20900837406313110324830018055746194181672997185649907662688147026112966031147475316400593772786412896980237527332741146165824292426544492907937111628515263685352494295154688 rfl
  have hInt114 : (19752725062336728123157652977756097438846870428158209940273310220513515183572134976433239758963627002435090264263339423600074280262201865136148840236491616562983693496503613 : Int) * 1099511627776 < ((920335113102 : Int)+1) * 23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2697469967920169438499973223701872564354042769948483598986517822332437816580700435331561907748074043796746096658840455034734484316533418215431864689948736314647505704845311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogK : Rat) * L2.lo))) = N3.frac (920335113102) 1099511627776 := root129_rdn_cert (920335113102 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((920335113104 : Int)-1) * 23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 < (19752725062355442665544018211269430673859602868168372366883953459028880776137054168366208714820927516183527762177138188482834419043773340923717609658121403419381415500165827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17879386994395215969799399404667528636779916894874002147451322446464665859540564099804015536997506664000738011283065536458584170163775834101949144635840543590325642699210751 rfl
  have hInt118 : (19752725062355442665544018211269430673859602868168372366883953459028880776137054168366208714820927516183527762177138188482834419043773340923717609658121403419381415500165827 : Int) * 1099511627776 ≤ (920335113104 : Int) * 23598307374233279763329991279448066746027039955598391261674664848445403847728175751732155680534486940776983623991581601200558776743077911123368976318464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5718920379838063793530591874780538109247123060724389114223342401980737988187611651928140143536980276776245612708516064741974606579302077021419831682623456409674357300789248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) / q11EdgeS003G014082P05LogDown)) + ((q11EdgeS003G014082P05LogK : Rat) * L2.hi))) = N3.frac (920335113104) 1099511627776 := root129_rup_cert (920335113104 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082P05LogPositive.lo = N3.frac (460167556551) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G014082P05LogPositive.hi = N3.frac (57520944569) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (920335113102 : Int) * 549755813888 = (460167556551 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogK : Rat) * L2.lo))) = q11EdgeS003G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (920335113104 : Int) * 68719476736 = (57520944569 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P05LogY * q11EdgeS003G014082P05LogP6) / ((1 : Rat) - (q11EdgeS003G014082P05LogY ^ 2))))) + ((q11EdgeS003G014082P05LogUp - q11EdgeS003G014082P05LogDown) / q11EdgeS003G014082P05LogDown)) + ((q11EdgeS003G014082P05LogK : Rat) * L2.hi))) = q11EdgeS003G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082P05LogValue : QI := ⟨((460167556551 : Rat) / 549755813888), ((57520944569 : Rat) / 68719476736)⟩
theorem q11EdgeS003G014082P05LogValue_exact : logI q11EdgeS003G014082P05LogArgument = q11EdgeS003G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P05LogArgument q11EdgeS003G014082P05LogK q11EdgeS003G014082P05LogPositive q11EdgeS003G014082P05LogValue q11EdgeS003G014082P05LogK_exact q11EdgeS003G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05LogArgument = N3.frac (23750252242503948004490892705414207809849) (10283629294549609917298906328959506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt7 : (0 : Int) * 10283629294549609917298906328959506250000 < (23750252242503948004490892705414207809849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23750252242503948004490892705414207809848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P05LogPositive.lo = N3.frac (460167556551) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082P05LogPositive.hi = N3.frac (57520944569) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G014082P05LogValue.lo = N3.frac (460167556551) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082P05LogValue.hi = N3.frac (57520944569) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (460167556551 : Int) * 549755813888 = (460167556551 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082P05LogPositive.lo = q11EdgeS003G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57520944569 : Int) * 68719476736 = (57520944569 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G014082P05LogPositive.hi = q11EdgeS003G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P05AtanMagnitude : Rat := ((151696281679895071957 : Rat) / 27175179245000000000)
def q11EdgeS003G014082P05AtanReduced : Rat := ((27175179245000000000 : Rat) / 151696281679895071957)
def q11EdgeS003G014082P05AtanRatio : Rat := ((-42995564699895071957 : Rat) / 633960305964580287828)
def q11EdgeS003G014082P05AtanDown : Rat := ((-74569532013 : Rat) / 1099511627776)
def q11EdgeS003G014082P05AtanUp : Rat := ((-18642383003 : Rat) / 274877906944)
def q11EdgeS003G014082P05AtanIndex : Nat := 1
theorem q11EdgeS003G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P05AtanArgument = q11EdgeS003G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P05AtanArgument = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt5 : (0 : Int) * 27175179245000000000 ≤ (151696281679895071957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151696281679895071957 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P05AtanMagnitude = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hInt8 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (151696281679895071957 : Int) * 27175179245000000000 = (151696281679895071957 : Int) * 27175179245000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P05AtanArgument = q11EdgeS003G014082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P05AtanMagnitude = q11EdgeS003G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P05AtanMagnitude = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt5 : (1 : Int) * 27175179245000000000 < (151696281679895071957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124521102434895071956 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27175179245000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27175179245000000000 * (151696281679895071957 : Int) = (27175179245000000000 : Int) * 1 * (151696281679895071957 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P05AtanMagnitude) = N3.frac (27175179245000000000) (151696281679895071957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P05AtanReduced = N3.frac (27175179245000000000) (151696281679895071957) := rfl
  have hInt14 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27175179245000000000 : Int) * 151696281679895071957 = (27175179245000000000 : Int) * 151696281679895071957 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P05AtanMagnitude) = q11EdgeS003G014082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P05AtanIndex_exact : atIdx q11EdgeS003G014082P05AtanReduced = q11EdgeS003G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P05AtanReduced = N3.frac (27175179245000000000) (151696281679895071957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (151696281679895071957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151696281679895071956 rfl
  have hInt12 : (1 : Int) * 151696281679895071957 ≤ (27175179245000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65705152280104928043 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (151696281679895071957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151696281679895071956 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (27175179245000000000 : Int) * 8 < (3 : Int) * 151696281679895071957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237687411079685215870 rfl
  have hBridge25 : q11EdgeS003G014082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P05AtanIndex]
theorem q11EdgeS003G014082P05AtanRatio_exact : (q11EdgeS003G014082P05AtanReduced - (q11EdgeS003G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P05AtanReduced * ((q11EdgeS003G014082P05AtanIndex : Rat) / 4)) = q11EdgeS003G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P05AtanReduced = N3.frac (27175179245000000000) (151696281679895071957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606785126719580287828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27175179245000000000 : Int) * 4 - (1 : Int) * 151696281679895071957) * (606785126719580287828 : Int) = (-42995564699895071957 : Int) * 151696281679895071957 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P05AtanReduced - ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-42995564699895071957) (606785126719580287828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27175179245000000000 : Int) * (1 : Int) * (151696281679895071957 : Int) = (6793794811250000000 : Int) * 151696281679895071957 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P05AtanReduced * ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6793794811250000000) (151696281679895071957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 151696281679895071957 + (6793794811250000000 : Int) * 1) * (151696281679895071957 : Int) = (158490076491145071957 : Int) * 1 * 151696281679895071957 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P05AtanReduced * ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (158490076491145071957) (151696281679895071957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (606785126719580287828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (151696281679895071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633960305964580287828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158490076491145071957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-42995564699895071957 : Int) * 151696281679895071957 * (633960305964580287828 : Int) = (-42995564699895071957 : Int) * 606785126719580287828 * (158490076491145071957 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P05AtanReduced - ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P05AtanReduced * ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42995564699895071957) (633960305964580287828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P05AtanRatio = N3.frac (-42995564699895071957) (633960305964580287828) := rfl
  have hInt35 : (633960305964580287828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (633960305964580287828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-42995564699895071957 : Int) * 633960305964580287828 = (-42995564699895071957 : Int) * 633960305964580287828 := rfl
  have hBridge38 : ((q11EdgeS003G014082P05AtanReduced - ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P05AtanReduced * ((q11EdgeS003G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P05AtanDown_exact : rdn q11EdgeS003G014082P05AtanRatio = q11EdgeS003G014082P05AtanDown := by
  have hBridge1 : q11EdgeS003G014082P05AtanRatio = N3.frac (-42995564699895071957) (633960305964580287828) := rfl
  have hInt2 : 0 < (633960305964580287828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-74569532013 : Int) * 633960305964580287828 ≤ (-42995564699895071957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267089113457080360132 rfl
  have hInt4 : (-42995564699895071957 : Int) * 1099511627776 < ((-74569532013 : Int)+1) * 633960305964580287828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366871192507499927695 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P05AtanRatio) = N3.frac (-74569532013) 1099511627776 := root129_rdn_cert (-74569532013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74569532013 : Int) * 1099511627776 = (-74569532013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P05AtanRatio) = q11EdgeS003G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P05AtanUp_exact : rup q11EdgeS003G014082P05AtanRatio = q11EdgeS003G014082P05AtanUp := by
  have hBridge1 : q11EdgeS003G014082P05AtanRatio = N3.frac (-42995564699895071957) (633960305964580287828) := rfl
  have hInt2 : 0 < (633960305964580287828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-74569532012 : Int)-1) * 633960305964580287828 < (-42995564699895071957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267089113457080360131 rfl
  have hInt4 : (-42995564699895071957 : Int) * 1099511627776 ≤ (-74569532012 : Int) * 633960305964580287828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366871192507499927696 rfl
  have hBridge5 : (rup q11EdgeS003G014082P05AtanRatio) = N3.frac (-74569532012) 1099511627776 := root129_rup_cert (-74569532012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P05AtanUp = N3.frac (-18642383003) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74569532012 : Int) * 274877906944 = (-18642383003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P05AtanRatio) = q11EdgeS003G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P05AtanH0 : Rat := ((992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G014082P05AtanH1 : Rat := ((820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G014082P05AtanH2 : Rat := ((135601840381273942718538569086283645226200369290321716518590667934375309557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G014082P05AtanH3 : Rat := ((16019220833687208374851971489847858490377315936631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G014082P05AtanH4 : Rat := ((13248138479819180435278415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P05AtanP1 : Rat := ((5560615104637831832169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P05AtanP2 : Rat := ((30920440341926405455948698407280063383244561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P05AtanP3 : Rat := ((171936667607368935749539519031590380132133301418090671158434082809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P05AtanP4 : Rat := ((956073630938629925546335492386621355625832288356413364839125236522863043851079536082721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P05AtanP5 : Rat := ((5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P05AtanP6 : Rat := ((29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P05AtanH6_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 6 0 = q11EdgeS003G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P05AtanH5_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 5 1 = q11EdgeS003G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5560615104637831832169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH6)) = q11EdgeS003G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 5 0 q11EdgeS003G014082P05AtanH6 q11EdgeS003G014082P05AtanH5 q11EdgeS003G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c051f2950b0e16e4 : q11EdgeS003G014082P05AtanH4 = N3.frac (13248138479819180435278415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanH4_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 4 2 = q11EdgeS003G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH4 = N3.frac (13248138479819180435278415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c051f2950b0e16e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5560615104637831832169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5560615104637831832169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH5) = N3.frac (-5560615104637831832169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5560615104637831832169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248138479819180435278415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH5)) = N3.frac (13248138479819180435278415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248138479819180435278415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248138479819180435278415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH5)) = q11EdgeS003G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 4 1 q11EdgeS003G014082P05AtanH5 q11EdgeS003G014082P05AtanH4 q11EdgeS003G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2f2671ee1ffa0ba : q11EdgeS003G014082P05AtanH3 = N3.frac (16019220833687208374851971489847858490377315936631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanH3_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 3 3 = q11EdgeS003G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH3 = N3.frac (16019220833687208374851971489847858490377315936631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2f2671ee1ffa0ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH4 = N3.frac (13248138479819180435278415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c051f2950b0e16e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5560615104637831832169 : Int) * (13248138479819180435278415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8185310993246246484080238575893532262563148015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH4) = N3.frac (-8185310993246246484080238575893532262563148015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8185310993246246484080238575893532262563148015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16019220833687208374851971489847858490377315936631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH4)) = N3.frac (16019220833687208374851971489847858490377315936631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16019220833687208374851971489847858490377315936631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16019220833687208374851971489847858490377315936631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH4)) = q11EdgeS003G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 3 2 q11EdgeS003G014082P05AtanH4 q11EdgeS003G014082P05AtanH3 q11EdgeS003G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bfd146d2b659958 : q11EdgeS003G014082P05AtanH2 = N3.frac (135601840381273942718538569086283645226200369290321716518590667934375309557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanH2_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 2 4 = q11EdgeS003G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH2 = N3.frac (135601840381273942718538569086283645226200369290321716518590667934375309557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bfd146d2b659958
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH3 = N3.frac (16019220833687208374851971489847858490377315936631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2f2671ee1ffa0ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5560615104637831832169 : Int) * (16019220833687208374851971489847858490377315936631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-89076721332330131875067694184216098503178153820188651354601913031282639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH3) = N3.frac (-89076721332330131875067694184216098503178153820188651354601913031282639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-89076721332330131875067694184216098503178153820188651354601913031282639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135601840381273942718538569086283645226200369290321716518590667934375309557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH3)) = N3.frac (135601840381273942718538569086283645226200369290321716518590667934375309557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135601840381273942718538569086283645226200369290321716518590667934375309557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135601840381273942718538569086283645226200369290321716518590667934375309557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH3)) = q11EdgeS003G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 2 3 q11EdgeS003G014082P05AtanH3 q11EdgeS003G014082P05AtanH2 q11EdgeS003G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e38492f2ab91459 : q11EdgeS003G014082P05AtanH1 = N3.frac (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanH1_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 1 5 = q11EdgeS003G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH1 = N3.frac (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e38492f2ab91459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH2 = N3.frac (135601840381273942718538569086283645226200369290321716518590667934375309557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bfd146d2b659958
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5560615104637831832169 : Int) * (135601840381273942718538569086283645226200369290321716518590667934375309557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-754029641840800174938212636470200129075383151687988069879231867635837545005657831279217845739133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH2) = N3.frac (-754029641840800174938212636470200129075383151687988069879231867635837545005657831279217845739133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-754029641840800174938212636470200129075383151687988069879231867635837545005657831279217845739133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH2)) = N3.frac (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH2)) = q11EdgeS003G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 1 4 q11EdgeS003G014082P05AtanH2 q11EdgeS003G014082P05AtanH1 q11EdgeS003G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc9c53ed38ae494b : q11EdgeS003G014082P05AtanH0 = N3.frac (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanH0_exact : hsum (-q11EdgeS003G014082P05AtanDown ^ 2) 0 6 = q11EdgeS003G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge8 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (-5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P05AtanH0 = N3.frac (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc9c53ed38ae494b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P05AtanH1 = N3.frac (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e38492f2ab91459
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5560615104637831832169 : Int) * (820092919904027981197268718965866963734815091652247352219973323408647081790529638265002749933364361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1520073692541627197445123859039475762745021177913705710419792059565348127198661271723999787376154791217909892346292643003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH1) = N3.frac (-1520073692541627197445123859039475762745021177913705710419792059565348127198661271723999787376154791217909892346292643003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1520073692541627197445123859039475762745021177913705710419792059565348127198661271723999787376154791217909892346292643003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH1)) = N3.frac (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P05AtanDown ^ 2)) * q11EdgeS003G014082P05AtanH1)) = q11EdgeS003G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P05AtanDown ^ 2) 0 5 q11EdgeS003G014082P05AtanH1 q11EdgeS003G014082P05AtanH0 q11EdgeS003G014082P05AtanH1_exact hBridge33
theorem q11EdgeS003G014082P05AtanP0_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e387adc4ea1f03f : q11EdgeS003G014082P05AtanP1 = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP1_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP1 = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e387adc4ea1f03f
  have hBridge2 : q11EdgeS003G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP0 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5560615104637831832169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5560615104637831832169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP0 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 0 q11EdgeS003G014082P05AtanP0 q11EdgeS003G014082P05AtanP1 q11EdgeS003G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e02f4798b6f8b933 : q11EdgeS003G014082P05AtanP2 = N3.frac (30920440341926405455948698407280063383244561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP2_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP2 = N3.frac (30920440341926405455948698407280063383244561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e02f4798b6f8b933
  have hBridge2 : q11EdgeS003G014082P05AtanP1 = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e387adc4ea1f03f
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5560615104637831832169 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30920440341926405455948698407280063383244561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP1 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (30920440341926405455948698407280063383244561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30920440341926405455948698407280063383244561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30920440341926405455948698407280063383244561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP1 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 1 q11EdgeS003G014082P05AtanP1 q11EdgeS003G014082P05AtanP2 q11EdgeS003G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24e28f10ed8450f1 : q11EdgeS003G014082P05AtanP3 = N3.frac (171936667607368935749539519031590380132133301418090671158434082809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP3_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP3 = N3.frac (171936667607368935749539519031590380132133301418090671158434082809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24e28f10ed8450f1
  have hBridge2 : q11EdgeS003G014082P05AtanP2 = N3.frac (30920440341926405455948698407280063383244561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e02f4798b6f8b933
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30920440341926405455948698407280063383244561 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (171936667607368935749539519031590380132133301418090671158434082809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP2 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (171936667607368935749539519031590380132133301418090671158434082809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171936667607368935749539519031590380132133301418090671158434082809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (171936667607368935749539519031590380132133301418090671158434082809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP2 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 2 q11EdgeS003G014082P05AtanP2 q11EdgeS003G014082P05AtanP3 q11EdgeS003G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18e6ee2b846a0903 : q11EdgeS003G014082P05AtanP4 = N3.frac (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP4_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP4 = N3.frac (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18e6ee2b846a0903
  have hBridge2 : q11EdgeS003G014082P05AtanP3 = N3.frac (171936667607368935749539519031590380132133301418090671158434082809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24e28f10ed8450f1
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171936667607368935749539519031590380132133301418090671158434082809 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP3 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP3 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 3 q11EdgeS003G014082P05AtanP3 q11EdgeS003G014082P05AtanP4 q11EdgeS003G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b6b4b5d1b1a7324 : q11EdgeS003G014082P05AtanP5 = N3.frac (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP5_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP5 = N3.frac (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b6b4b5d1b1a7324
  have hBridge2 : q11EdgeS003G014082P05AtanP4 = N3.frac (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18e6ee2b846a0903
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (956073630938629925546335492386621355625832288356413364839125236522863043851079536082721 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP4 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP4 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 4 q11EdgeS003G014082P05AtanP4 q11EdgeS003G014082P05AtanP5 q11EdgeS003G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_189a0193749e5975 : q11EdgeS003G014082P05AtanP6 = N3.frac (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanP6_exact : (q11EdgeS003G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P05AtanP6 = N3.frac (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_189a0193749e5975
  have hBridge2 : q11EdgeS003G014082P05AtanP5 = N3.frac (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b6b4b5d1b1a7324
  have hBridge3 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-74569532013 : Int) * (-74569532013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5560615104637831832169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P05AtanDown ^ 2) = (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanDown) := pow_two q11EdgeS003G014082P05AtanDown
  have hBridge10 : (q11EdgeS003G014082P05AtanDown ^ 2) = N3.frac (5560615104637831832169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5316357473343281456769403239426194943034869844968042615899791382533462176508350405163885636106168480572851849 : Int) * (5560615104637831832169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P05AtanP5 * (q11EdgeS003G014082P05AtanDown ^ 2)) = N3.frac (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P05AtanP5 * (q11EdgeS003G014082P05AtanDown ^ 2)) = q11EdgeS003G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P05AtanDown ^ 2) 5 q11EdgeS003G014082P05AtanP5 q11EdgeS003G014082P05AtanP6 q11EdgeS003G014082P05AtanP5_exact hBridge19
def q11EdgeS003G014082P05AtanSeries : QI := ⟨((-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613 : Rat) / (5005 * 2 ^ 520)), ((-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G014082P05AtanShifted : QI := ⟨((290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211 : Rat) / (477313995361328125 * 2 ^ 520)), ((290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P05AtanPositive : QI := ⟨((2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P05AtanValue : QI := ⟨((1532207453193 : Rat) / 1099511627776), ((1532207453195 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a3e9b1e2ff176552 : q11EdgeS003G014082P05AtanSeries.lo = N3.frac (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad10fdcdb9e6d772 : q11EdgeS003G014082P05AtanSeries.hi = N3.frac (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanSeries_exact : atser q11EdgeS003G014082P05AtanRatio = q11EdgeS003G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P05AtanRatio q11EdgeS003G014082P05AtanDown q11EdgeS003G014082P05AtanUp q11EdgeS003G014082P05AtanH0 q11EdgeS003G014082P05AtanP6 q11EdgeS003G014082P05AtanSeries
    q11EdgeS003G014082P05AtanDown_exact q11EdgeS003G014082P05AtanUp_exact q11EdgeS003G014082P05AtanH0_exact q11EdgeS003G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05AtanDown = N3.frac (-74569532013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P05AtanUp = N3.frac (-18642383003) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G014082P05AtanH0 = N3.frac (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc9c53ed38ae494b
  have hBridge7 : q11EdgeS003G014082P05AtanP6 = N3.frac (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_189a0193749e5975
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-74569532013 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74569532012 rfl
  have hBridge11 : q11EdgeS003G014082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-74569532013 : Int) * (992646129370918179820083757362120095854191709061337346729384060208583986349285198660689461225476910311604811317161492306757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-74021157321705222761297426324955938921349777229088577457529285525495923027472177621195347503504922674673544782919898596859569327711841 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) = N3.frac (-74021157321705222761297426324955938921349777229088577457529285525495923027472177621195347503504922674673544782919898596859569327711841) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P05AtanDown) = N3.frac (74569532013) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-74569532013) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (74569532013 : Int) * (29562217667926870273122967487677699729432090555371529785758466119117647032131242970072005673514142854630910024870108273529069330481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) = N3.frac (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat)) = N3.frac (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-74021157321705222761297426324955938921349777229088577457529285525495923027472177621195347503504922674673544782919898596859569327711841 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) - (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat))) = N3.frac (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-74021157321705222761297426324955938921349777229088577457529285525495923027472177621195347503504922674673544782919898596859569327711841 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2204440736763746956174541177557940413000087714978292239467898970755319251675745162274265627986230501806654850398874165069702095925399406188253 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1163319147691555795893606545740757282682435912035790709281864291683729160045738068995450215082630406425997939009823137247501182904705945483190371575631040912803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) + (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat))) = N3.frac (-1163319147691555795893606545740757282682435912035790709281864291683729160045738068995450215082630406425997939009823137247501182904705945483190371575631040912803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18642383003 : Int) * 1099511627776 - (-74569532013 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P05AtanUp - q11EdgeS003G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1163319147691555795893606545740757282682435912035790709281864291683729160045738068995450215082630406425997939009823137247501182904705945483190371575631040912803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) + (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P05AtanUp - q11EdgeS003G014082P05AtanDown)) = N3.frac (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P05AtanSeries.lo = N3.frac (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e9b1e2ff176552
  have hBridge53 : q11EdgeS003G014082P05AtanSeries.hi = N3.frac (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad10fdcdb9e6d772
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) - (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat))) = q11EdgeS003G014082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P05AtanDown * q11EdgeS003G014082P05AtanH0) + (((-q11EdgeS003G014082P05AtanDown) * q11EdgeS003G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P05AtanUp - q11EdgeS003G014082P05AtanDown)) = q11EdgeS003G014082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a8ea6968a23477c7 : q11EdgeS003G014082P05AtanShifted.lo = N3.frac (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d792d4847c5f0a9 : q11EdgeS003G014082P05AtanShifted.hi = N3.frac (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanShifted_exact : atanS q11EdgeS003G014082P05AtanReduced = q11EdgeS003G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P05AtanReduced q11EdgeS003G014082P05AtanRatio q11EdgeS003G014082P05AtanIndex q11EdgeS003G014082P05AtanSeries q11EdgeS003G014082P05AtanShifted
    q11EdgeS003G014082P05AtanIndex_exact q11EdgeS003G014082P05AtanRatio_exact q11EdgeS003G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P05AtanSeries.lo = N3.frac (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e9b1e2ff176552
  have hBridge9 : q11EdgeS003G014082P05AtanSeries.hi = N3.frac (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad10fdcdb9e6d772
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1163319147691557493312973853825913537079142631649908719349404824968753550327945550591274005406405357610531488407309528371735990037813049153804234133173805867613 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P05AtanSeries.lo) = N3.frac (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1163319147675931444399275004622692388547321114675518975577826111073679079462813083442657288153928274380165161694168203457238542757114228364915533707673058581923 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P05AtanSeries.hi) = N3.frac (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P05AtanShifted.lo = N3.frac (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8ea6968a23477c7
  have hBridge21 : q11EdgeS003G014082P05AtanShifted.hi = N3.frac (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d792d4847c5f0a9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P05AtanSeries.lo) = q11EdgeS003G014082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P05AtanSeries.hi) = q11EdgeS003G014082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3e0ca538c76a6a84 : q11EdgeS003G014082P05AtanPositive.lo = N3.frac (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7f1979d5c902a80 : q11EdgeS003G014082P05AtanPositive.hi = N3.frac (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P05AtanPositive_exact : atanP q11EdgeS003G014082P05AtanMagnitude = q11EdgeS003G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P05AtanMagnitude q11EdgeS003G014082P05AtanReduced q11EdgeS003G014082P05AtanShifted q11EdgeS003G014082P05AtanPositive
    q11EdgeS003G014082P05AtanReduced_exact q11EdgeS003G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05AtanMagnitude = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt7 : (1 : Int) * 27175179245000000000 < (151696281679895071957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124521102434895071956 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P05AtanShifted.lo = N3.frac (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8ea6968a23477c7
  have hBridge24 : q11EdgeS003G014082P05AtanShifted.hi = N3.frac (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d792d4847c5f0a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (290413623642507688103096592478136091498942413771528028193736204317839198903748058362042520084282530097157186007333969606326091103184330752756051483958431841987081515084517837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P05AtanShifted.hi) = N3.frac (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (290413623641017471948229690938126130355896422782434999474405203267625221620351169937947331858976748563797683432923349397379976055804533534112434237765563696237805066682396211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P05AtanShifted.lo) = N3.frac (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P05AtanPositive.lo = N3.frac (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e0ca538c76a6a84
  have hBridge46 : q11EdgeS003G014082P05AtanPositive.hi = N3.frac (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f1979d5c902a80
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P05AtanShifted.hi) = q11EdgeS003G014082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P05AtanShifted.lo) = q11EdgeS003G014082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P05AtanValue_exact : atanI q11EdgeS003G014082P05AtanArgument = q11EdgeS003G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P05AtanArgument q11EdgeS003G014082P05AtanMagnitude q11EdgeS003G014082P05AtanPositive q11EdgeS003G014082P05AtanValue
    q11EdgeS003G014082P05AtanMagnitude_exact q11EdgeS003G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05AtanArgument = N3.frac (151696281679895071957) (27175179245000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27175179245000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27175179244999999999 rfl
  have hInt7 : (0 : Int) * 27175179245000000000 ≤ (151696281679895071957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151696281679895071957 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P05AtanPositive.lo = N3.frac (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e0ca538c76a6a84
  have hBridge10 : q11EdgeS003G014082P05AtanPositive.hi = N3.frac (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f1979d5c902a80
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1532207453193 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1319085488871453596586116696555585682043666018382544893774868347216044479407642784518915529019130502513086331387636931439605284074907620474833323926991441430328577462766665728 rfl
  have hInt13 : (2283072262853103081893899921729130403715439009998686033793795165312451596005663236372247029660149397845806905770205263105921599503452568736922145402554339729511242899598372403 : Int) * 1099511627776 < ((1532207453193 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319246510380565409355484746706627693640763325662009033361518982516070485692896830200161152189984528140932454018206884100507952826308018748357604131491246569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P05AtanPositive.lo) = N3.frac (1532207453193) 1099511627776 := root129_rdn_cert (1532207453193 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1532207453195 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1319263488802058624201867979325077533995276624880670199939253792926441420506353831879226053276682846826940631755998972203729082777995903088968977620829563779257458715938258943 rfl
  have hInt17 : (2283072262854593298056958483265400459888193008204090129391548313082888342924742061445002792710957877452761791750661458468137808477861585033266328833253286071376473988292907469 : Int) * 1099511627776 ≤ (1532207453195 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 319068510449960381739733463937135841689152719163883727197133536805673544594185782839850627932432183827078153649844843336384154123219736134221950437653124220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G014082P05AtanPositive.hi) = N3.frac (1532207453195) 1099511627776 := root129_rup_cert (1532207453195 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P05AtanValue.lo = N3.frac (1532207453193) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P05AtanValue.hi = N3.frac (1532207453195) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1532207453193 : Int) * 1099511627776 = (1532207453193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P05AtanPositive.lo) = q11EdgeS003G014082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1532207453195 : Int) * 1099511627776 = (1532207453195 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P05AtanPositive.hi) = q11EdgeS003G014082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P05 : EV := ⟨⟨((-272897503713 : Rat) / 549755813888), ((-545795007423 : Rat) / 1099511627776)⟩, ⟨((460167556551 : Rat) / 1099511627776), ((57520944569 : Rat) / 137438953472)⟩, ⟨((1532207453193 : Rat) / 1099511627776), ((1532207453195 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P05AtU_exact : edge q11EdgeS003G014082P05U q11EdgeS003G014082Y = q11EdgeS003G014082P05 := by
  refine q11Edge082_exact q11EdgeS003G014082P05U q11EdgeS003G014082Y q11EdgeS003G014082P05LogArgument q11EdgeS003G014082P05AtanArgument q11EdgeS003G014082P05LogValue q11EdgeS003G014082P05AtanValue q11EdgeS003G014082P05
    q11EdgeS003G014082P05LogArgument_exact q11EdgeS003G014082P05AtanArgument_exact q11EdgeS003G014082P05LogValue_exact q11EdgeS003G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P05U = N3.frac (151696281679895071957) (101408230901389902500) := rfl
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
  have hInt18 : (0 : Int) * 101408230901389902500 ≤ (151696281679895071957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151696281679895071957 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P05LogValue.lo = N3.frac (460167556551) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082P05LogValue.hi = N3.frac (57520944569) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (460167556551 : Int) * (1099511627776 : Int) = (460167556551 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) = N3.frac (460167556551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (57520944569 : Int) * (137438953472 : Int) = (57520944569 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) = N3.frac (57520944569) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P05AtanValue.lo = N3.frac (1532207453193) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P05AtanValue.hi = N3.frac (1532207453195) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((460167556551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-639344071225 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-639344071225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4459981161130867017544997273600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (151696281679895071957 : Int) * (-639344071225 : Int) * (4459981161130867017544997273600 : Int) = (-3879444732756739901432108325493 : Int) * 101408230901389902500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (-3879444732756739901432108325493) (4459981161130867017544997273600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1532207453193 : Int) * (348436028213348985745702912 : Int) = (130118788065764758060265625 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.lo) = N3.frac (130118788065764758060265625) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4459981161130867017544997273600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4459981161130867017544997273600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3879444732756739901432108325493 : Int) * 348436028213348985745702912 + (130118788065764758060265625 : Int) * 4459981161130867017544997273600) * (4459981161130867017544997273600 : Int) = (-2213924245514950998260708325493 : Int) * 4459981161130867017544997273600 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.lo)) = N3.frac (-2213924245514950998260708325493) (4459981161130867017544997273600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((57520944569 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79918008903 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-79918008903) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (101408230901389902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (151696281679895071957 : Int) * (-79918008903 : Int) * (13937441128533959429828116480000 : Int) = (-12123264789845850156765351633171 : Int) * 101408230901389902500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (-12123264789845850156765351633171) (13937441128533959429828116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1532207453195 : Int) * (348436028213348985745702912 : Int) = (130118788065934602930546875 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.hi) = N3.frac (130118788065934602930546875) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13937441128533959429828116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12123264789845850156765351633171 : Int) * 348436028213348985745702912 + (130118788065934602930546875 : Int) * 13937441128533959429828116480000) * (13937441128533959429828116480000 : Int) = (-6918513267208466039543476633171 : Int) * 13937441128533959429828116480000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.hi)) = N3.frac (-6918513267208466039543476633171) (13937441128533959429828116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4459981161130867017544997273600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-545795007426 : Int) * 4459981161130867017544997273600 ≤ (-2213924245514950998260708325493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345226956282703448098086060032 rfl
  have hInt80 : (-2213924245514950998260708325493 : Int) * 1099511627776 < ((-545795007426 : Int)+1) * 4459981161130867017544997273600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4114754204848163569446911213567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.lo))) = N3.frac (-545795007426) 1099511627776 := root129_rdn_cert (-545795007426 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13937441128533959429828116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-545795007423 : Int)-1) * 13937441128533959429828116480000 < (-6918513267208466039543476633171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522786572687664385470500962303 rfl
  have hInt84 : (-6918513267208466039543476633171 : Int) * 1099511627776 ≤ (-545795007423 : Int) * 13937441128533959429828116480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12414654555846295044357615517696 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.hi))) = N3.frac (-545795007423) 1099511627776 := root129_rup_cert (-545795007423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P05.g.lo = N3.frac (-272897503713) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-545795007426 : Int) * 549755813888 = (-272897503713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.lo))) = q11EdgeS003G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P05.g.hi = N3.frac (-545795007423) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-545795007423 : Int) * 1099511627776 = (-545795007423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P05AtanValue.hi))) = q11EdgeS003G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P05.l.lo = N3.frac (460167556551) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (460167556551 : Int) * 1099511627776 = (460167556551 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.lo) = q11EdgeS003G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P05.l.hi = N3.frac (57520944569) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (57520944569 : Int) * 137438953472 = (57520944569 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P05LogValue.hi) = q11EdgeS003G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P05.a.lo = N3.frac (1532207453193) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1532207453193 : Int) * 1099511627776 = (1532207453193 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P05AtanValue.lo = q11EdgeS003G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P05.a.hi = N3.frac (1532207453195) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1532207453195 : Int) * 1099511627776 = (1532207453195 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P05AtanValue.hi = q11EdgeS003G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P05_exact : edge (q11EdgeS003G014082X - pinnedEdge 5) q11EdgeS003G014082Y = q11EdgeS003G014082P05 := by
  rw [q11EdgeS003G014082P05U_exact]
  exact q11EdgeS003G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
