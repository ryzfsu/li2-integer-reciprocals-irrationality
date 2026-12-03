/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082F02U : Rat := ((24724534330619394369109 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082F02LogArgument : Rat := ((613451013227286849977774473408423936133453881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082F02AtanArgument : Rat := ((24724534330619394369109 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082F02U_exact : q11EdgeS003G017082X + frequencyEdge 2 = q11EdgeS003G017082F02U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 2 + (5 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (24724534330619394369109 : Int) * 5081936475708313205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G017082X + frequencyEdge 2) = N3.frac (24724534330619394369109) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082F02U = N3.frac (24724534330619394369109) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24724534330619394369109 : Int) * 5081936475708313205000 = (24724534330619394369109 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X + frequencyEdge 2) = q11EdgeS003G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082F02LogArgument_exact : q11EdgeS003G017082F02U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082F02LogArgument := by
  have hBridge1 : q11EdgeS003G017082F02U = N3.frac (24724534330619394369109) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24724534330619394369109 : Int) * (24724534330619394369109 : Int) * (25826078343134631049929012346377372025000000 : Int) = (611302597865977023586071973408423936133453881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082F02U * q11EdgeS003G017082F02U) = N3.frac (611302597865977023586071973408423936133453881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02U ^ 2) = (q11EdgeS003G017082F02U * q11EdgeS003G017082F02U) := pow_two q11EdgeS003G017082F02U
  have hBridge8 : (q11EdgeS003G017082F02U ^ 2) = N3.frac (611302597865977023586071973408423936133453881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((611302597865977023586071973408423936133453881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082F02U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082F02LogArgument = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 = (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082F02U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082F02AtanArgument_exact : q11EdgeS003G017082F02U / q11EdgeS003G017082Y = q11EdgeS003G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G017082F02U = N3.frac (24724534330619394369109) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24724534330619394369109 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (24724534330619394369109 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082F02U / q11EdgeS003G017082Y) = N3.frac (24724534330619394369109) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082F02AtanArgument = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24724534330619394369109 : Int) * 1465747372950000000000 = (24724534330619394369109 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082F02U / q11EdgeS003G017082Y) = q11EdgeS003G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082F02LogK : Int := 5
def q11EdgeS003G017082F02LogDown : Rat := ((816152419117 : Rat) / 1099511627776)
def q11EdgeS003G017082F02LogUp : Rat := ((408076209559 : Rat) / 549755813888)
def q11EdgeS003G017082F02LogY : Rat := ((-283359208659 : Rat) / 1915664046893)
theorem q11EdgeS003G017082F02LogK_exact : logRed q11EdgeS003G017082F02LogArgument = q11EdgeS003G017082F02LogK := by
  have hBridge1 : q11EdgeS003G017082F02LogArgument = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6642391768635916755832330772645022640911479 : Int) * 613451013227286849977774473408423936133453881 + (157777805309163243866657261695950825869109210 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082F02LogArgument.num = (613451013227286849977774473408423936133453881 : Int) ∧ q11EdgeS003G017082F02LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (-6642391768635916755832330772645022640911479) (157777805309163243866657261695950825869109210) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 613451013227286849977774473408423936133453881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (613451013227286849977774473408423936133453881 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 613451013227286849977774473408423936133453881 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (413217253490154096798864197542037952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (613451013227286849977774473408423936133453881 : Int) * 1 * (413217253490154096798864197542037952400000000 : Int) = (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (613451013227286849977774473408423936133453881) (413217253490154096798864197542037952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (413217253490154096798864197542037952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413217253490154096798864197542037952399999999 rfl
  have hInt41 : (4 : Int) * 413217253490154096798864197542037952400000000 < (613451013227286849977774473408423936133453881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187484025721244162737866630057119998800361642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 613451013227286849977774473408423936133453881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G017082F02LogDown_exact : rdn (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK) = q11EdgeS003G017082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogArgument = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (826434506980308193597728395084075904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613451013227286849977774473408423936133453881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK) = N3.frac (613451013227286849977774473408423936133453881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (826434506980308193597728395084075904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816152419117 : Int) * 826434506980308193597728395084075904800000000 ≤ (613451013227286849977774473408423936133453881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626916592139919475326948581804348205734598656 rfl
  have hInt18 : (613451013227286849977774473408423936133453881 : Int) * 1099511627776 < ((816152419117 : Int)+1) * 826434506980308193597728395084075904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199517914840388718270779813279727699065401343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK)) = N3.frac (816152419117) 1099511627776 := root129_rdn_cert (816152419117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F02LogDown = N3.frac (816152419117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816152419117 : Int) * 1099511627776 = (816152419117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK)) = q11EdgeS003G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F02LogUp_exact : rup (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK) = q11EdgeS003G017082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogArgument = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (826434506980308193597728395084075904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613451013227286849977774473408423936133453881 : Int) * 1 * (826434506980308193597728395084075904800000000 : Int) = (613451013227286849977774473408423936133453881 : Int) * 25826078343134631049929012346377372025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK) = N3.frac (613451013227286849977774473408423936133453881) (826434506980308193597728395084075904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (826434506980308193597728395084075904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816152419118 : Int)-1) * 826434506980308193597728395084075904800000000 < (613451013227286849977774473408423936133453881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626916592139919475326948581804348205734598655 rfl
  have hInt18 : (613451013227286849977774473408423936133453881 : Int) * 1099511627776 ≤ (816152419118 : Int) * 826434506980308193597728395084075904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199517914840388718270779813279727699065401344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK)) = N3.frac (816152419118) 1099511627776 := root129_rup_cert (816152419118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082F02LogUp = N3.frac (408076209559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816152419118 : Int) * 549755813888 = (408076209559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082F02LogArgument / pow2z q11EdgeS003G017082F02LogK)) = q11EdgeS003G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082F02LogY_exact : logCoordinate q11EdgeS003G017082F02LogDown = q11EdgeS003G017082F02LogY := by
  have hBridge1 : q11EdgeS003G017082F02LogDown = N3.frac (816152419117) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816152419117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283359208659 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082F02LogDown - (1 : Rat)) = N3.frac (-283359208659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816152419117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915664046893 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082F02LogDown + (1 : Rat)) = N3.frac (1915664046893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283359208659 : Int) * 1099511627776 * (1915664046893 : Int) = (-283359208659 : Int) * 1099511627776 * (1915664046893 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082F02LogDown - (1 : Rat)) / (q11EdgeS003G017082F02LogDown + (1 : Rat))) = N3.frac (-283359208659) (1915664046893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082F02LogDown = ((q11EdgeS003G017082F02LogDown - (1 : Rat)) / (q11EdgeS003G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082F02LogDown = N3.frac (-283359208659) (1915664046893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt23 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283359208659 : Int) * 1915664046893 = (-283359208659 : Int) * 1915664046893 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082F02LogDown = q11EdgeS003G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082F02LogH0 : Rat := ((258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188 : Rat) / 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865)
def q11EdgeS003G017082F02LogH1 : Rat := ((70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249 : Rat) / 209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155)
def q11EdgeS003G017082F02LogH2 : Rat := ((3865959453854512696652291925461445485056946702599026548656374173535603306848 : Rat) / 19027284875805527817504445360722779071865733652624582313362217965715259471865)
def q11EdgeS003G017082F02LogH3 : Rat := ((150705291408567657770440658259672271901413367241895 : Rat) / 1036974600906865428057116175456572986936810896661277)
def q11EdgeS003G017082F02LogH4 : Rat := ((41090088116329819437692468 : Rat) / 363307105315288144192391451)
def q11EdgeS003G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F02LogP1 : Rat := ((80292441131854700578281 : Rat) / 3669768740558466102953449)
def q11EdgeS003G017082F02LogP2 : Rat := ((6446876102912352550894248212430135875808914961 : Rat) / 13467202609180070494248262018916532297880660995601)
def q11EdgeS003G017082F02LogP3 : Rat := ((517635419977450913578659253396556126689559219176442944906821852562041 : Rat) / 49421519157936435889621936001877348238612295201622291723018747962896777849)
def q11EdgeS003G017082F02LogP4 : Rat := ((41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521 : Rat) / 181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201)
def q11EdgeS003G017082F02LogP5 : Rat := ((3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401 : Rat) / 665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249)
def q11EdgeS003G017082F02LogP6 : Rat := ((267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681 : Rat) / 2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801)
theorem q11EdgeS003G017082F02LogH6_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 6 0 = q11EdgeS003G017082F02LogH6 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082F02LogH5_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 5 1 = q11EdgeS003G017082F02LogH5 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3669768740558466102953449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH6)) = q11EdgeS003G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 5 0 q11EdgeS003G017082F02LogH6 q11EdgeS003G017082F02LogH5 q11EdgeS003G017082F02LogH6_exact hBridge32
theorem q11EdgeS003G017082F02LogH4_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 4 2 = q11EdgeS003G017082F02LogH4 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH4 = N3.frac (41090088116329819437692468) (363307105315288144192391451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40367456146143127132487939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (1 : Int) * (40367456146143127132487939 : Int) = (80292441131854700578281 : Int) * 3669768740558466102953449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH5) = N3.frac (80292441131854700578281) (40367456146143127132487939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40367456146143127132487939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363307105315288144192391451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40367456146143127132487939 + (80292441131854700578281 : Int) * 9) * (363307105315288144192391451 : Int) = (41090088116329819437692468 : Int) * 9 * 40367456146143127132487939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH5)) = N3.frac (41090088116329819437692468) (363307105315288144192391451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363307105315288144192391451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363307105315288144192391451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41090088116329819437692468 : Int) * 363307105315288144192391451 = (41090088116329819437692468 : Int) * 363307105315288144192391451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH5)) = q11EdgeS003G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 4 1 q11EdgeS003G017082F02LogH5 q11EdgeS003G017082F02LogH4 q11EdgeS003G017082F02LogH5_exact hBridge32
theorem q11EdgeS003G017082F02LogH3_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 3 3 = q11EdgeS003G017082F02LogH3 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH3 = N3.frac (150705291408567657770440658259672271901413367241895) (1036974600906865428057116175456572986936810896661277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH4 = N3.frac (41090088116329819437692468) (363307105315288144192391451) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363307105315288144192391451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148139228700980775436730882208081855276687270951611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (41090088116329819437692468 : Int) * (148139228700980775436730882208081855276687270951611 : Int) = (366580386798126047672825150227202374960870898612 : Int) * 3669768740558466102953449 * 363307105315288144192391451 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH4) = N3.frac (366580386798126047672825150227202374960870898612) (148139228700980775436730882208081855276687270951611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148139228700980775436730882208081855276687270951611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1036974600906865428057116175456572986936810896661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148139228700980775436730882208081855276687270951611 + (366580386798126047672825150227202374960870898612 : Int) * 7) * (1036974600906865428057116175456572986936810896661277 : Int) = (150705291408567657770440658259672271901413367241895 : Int) * 7 * 148139228700980775436730882208081855276687270951611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH4)) = N3.frac (150705291408567657770440658259672271901413367241895) (1036974600906865428057116175456572986936810896661277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1036974600906865428057116175456572986936810896661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1036974600906865428057116175456572986936810896661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150705291408567657770440658259672271901413367241895 : Int) * 1036974600906865428057116175456572986936810896661277 = (150705291408567657770440658259672271901413367241895 : Int) * 1036974600906865428057116175456572986936810896661277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH4)) = q11EdgeS003G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 3 2 q11EdgeS003G017082F02LogH4 q11EdgeS003G017082F02LogH3 q11EdgeS003G017082F02LogH4_exact hBridge32
theorem q11EdgeS003G017082F02LogH2_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 2 4 = q11EdgeS003G017082F02LogH2 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH2 = N3.frac (3865959453854512696652291925461445485056946702599026548656374173535603306848) (19027284875805527817504445360722779071865733652624582313362217965715259471865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH3 = N3.frac (150705291408567657770440658259672271901413367241895) (1036974600906865428057116175456572986936810896661277) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1036974600906865428057116175456572986936810896661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3805456975161105563500889072144555814373146730524916462672443593143051894373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (150705291408567657770440658259672271901413367241895 : Int) * (3805456975161105563500889072144555814373146730524916462672443593143051894373 : Int) = (12100495738681426630280570663377934136759994414822017196786116078510282495 : Int) * 3669768740558466102953449 * 1036974600906865428057116175456572986936810896661277 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH3) = N3.frac (12100495738681426630280570663377934136759994414822017196786116078510282495) (3805456975161105563500889072144555814373146730524916462672443593143051894373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3805456975161105563500889072144555814373146730524916462672443593143051894373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19027284875805527817504445360722779071865733652624582313362217965715259471865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3805456975161105563500889072144555814373146730524916462672443593143051894373 + (12100495738681426630280570663377934136759994414822017196786116078510282495 : Int) * 5) * (19027284875805527817504445360722779071865733652624582313362217965715259471865 : Int) = (3865959453854512696652291925461445485056946702599026548656374173535603306848 : Int) * 5 * 3805456975161105563500889072144555814373146730524916462672443593143051894373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH3)) = N3.frac (3865959453854512696652291925461445485056946702599026548656374173535603306848) (19027284875805527817504445360722779071865733652624582313362217965715259471865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19027284875805527817504445360722779071865733652624582313362217965715259471865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19027284875805527817504445360722779071865733652624582313362217965715259471865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3865959453854512696652291925461445485056946702599026548656374173535603306848 : Int) * 19027284875805527817504445360722779071865733652624582313362217965715259471865 = (3865959453854512696652291925461445485056946702599026548656374173535603306848 : Int) * 19027284875805527817504445360722779071865733652624582313362217965715259471865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH3)) = q11EdgeS003G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 2 3 q11EdgeS003G017082F02LogH3 q11EdgeS003G017082F02LogH2 q11EdgeS003G017082F02LogH3_exact hBridge32
theorem q11EdgeS003G017082F02LogH1_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 1 5 = q11EdgeS003G017082F02LogH1 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH1 = N3.frac (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249) (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH2 = N3.frac (3865959453854512696652291925461445485056946702599026548656374173535603306848) (19027284875805527817504445360722779071865733652624582313362217965715259471865) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19027284875805527817504445360722779071865733652624582313362217965715259471865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (3865959453854512696652291925461445485056946702599026548656374173535603306848 : Int) * (69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385 : Int) = (310407321866750609515466561137609922260576557704885232746825614593320481237339562757793201487368288 : Int) * 3669768740558466102953449 * 19027284875805527817504445360722779071865733652624582313362217965715259471865 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH2) = N3.frac (310407321866750609515466561137609922260576557704885232746825614593320481237339562757793201487368288) (69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385 + (310407321866750609515466561137609922260576557704885232746825614593320481237339562757793201487368288 : Int) * 3) * (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 : Int) = (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249 : Int) * 3 * 69825735254932001938254451363664658104205713091175518252776336226931046714319350456464273648420212385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH2)) = N3.frac (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249) (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249 : Int) * 209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 = (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249 : Int) * 209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH2)) = q11EdgeS003G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 1 4 q11EdgeS003G017082F02LogH2 q11EdgeS003G017082F02LogH1 q11EdgeS003G017082F02LogH2_exact hBridge32
theorem q11EdgeS003G017082F02LogH0_exact : hsum (q11EdgeS003G017082F02LogY ^ 2) 0 6 = q11EdgeS003G017082F02LogH0 := by
  have hBridge1 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt2 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge6 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge8 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082F02LogH0 = N3.frac (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188) (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082F02LogH1 = N3.frac (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249) (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155) := rfl
  have hInt19 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80292441131854700578281 : Int) * (70756957220532253766800851047077487870987442764290173951016813070711008158031369144737653252882317249 : Int) * (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) = (1893749607432915794103801076879755277461975281410116810605631780641238371847294943307226587362896522136490581967253200356323 : Int) * 3669768740558466102953449 * 209477205764796005814763354090993974312617139273526554758329008680793140142958051369392820945260637155 := rfl
  have hBridge23 : ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH1) = N3.frac (1893749607432915794103801076879755277461975281410116810605631780641238371847294943307226587362896522136490581967253200356323) (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 + (1893749607432915794103801076879755277461975281410116810605631780641238371847294943307226587362896522136490581967253200356323 : Int) * 1) * (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) = (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188 : Int) * 1 * 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH1)) = N3.frac (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188) (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188 : Int) * 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 = (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188 : Int) * 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082F02LogY ^ 2) * q11EdgeS003G017082F02LogH1)) = q11EdgeS003G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 0 5 q11EdgeS003G017082F02LogH1 q11EdgeS003G017082F02LogH0 q11EdgeS003G017082F02LogH1_exact hBridge32
theorem q11EdgeS003G017082F02LogP0_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F02LogP0 := by
  have hBridge1 : q11EdgeS003G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082F02LogP1_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F02LogP1 := by
  have hBridge1 : q11EdgeS003G017082F02LogP1 = N3.frac (80292441131854700578281) (3669768740558466102953449) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80292441131854700578281 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP0 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80292441131854700578281 : Int) * 3669768740558466102953449 = (80292441131854700578281 : Int) * 3669768740558466102953449 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP0 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 0 q11EdgeS003G017082F02LogP0 q11EdgeS003G017082F02LogP1 q11EdgeS003G017082F02LogP0_exact hBridge19
theorem q11EdgeS003G017082F02LogP2_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F02LogP2 := by
  have hBridge1 : q11EdgeS003G017082F02LogP2 = N3.frac (6446876102912352550894248212430135875808914961) (13467202609180070494248262018916532297880660995601) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP1 = N3.frac (80292441131854700578281) (3669768740558466102953449) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13467202609180070494248262018916532297880660995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80292441131854700578281 : Int) * (80292441131854700578281 : Int) * (13467202609180070494248262018916532297880660995601 : Int) = (6446876102912352550894248212430135875808914961 : Int) * 3669768740558466102953449 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP1 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (6446876102912352550894248212430135875808914961) (13467202609180070494248262018916532297880660995601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13467202609180070494248262018916532297880660995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13467202609180070494248262018916532297880660995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6446876102912352550894248212430135875808914961 : Int) * 13467202609180070494248262018916532297880660995601 = (6446876102912352550894248212430135875808914961 : Int) * 13467202609180070494248262018916532297880660995601 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP1 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 1 q11EdgeS003G017082F02LogP1 q11EdgeS003G017082F02LogP2 q11EdgeS003G017082F02LogP1_exact hBridge19
theorem q11EdgeS003G017082F02LogP3_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F02LogP3 := by
  have hBridge1 : q11EdgeS003G017082F02LogP3 = N3.frac (517635419977450913578659253396556126689559219176442944906821852562041) (49421519157936435889621936001877348238612295201622291723018747962896777849) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP2 = N3.frac (6446876102912352550894248212430135875808914961) (13467202609180070494248262018916532297880660995601) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (13467202609180070494248262018916532297880660995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49421519157936435889621936001877348238612295201622291723018747962896777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6446876102912352550894248212430135875808914961 : Int) * (80292441131854700578281 : Int) * (49421519157936435889621936001877348238612295201622291723018747962896777849 : Int) = (517635419977450913578659253396556126689559219176442944906821852562041 : Int) * 13467202609180070494248262018916532297880660995601 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP2 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (517635419977450913578659253396556126689559219176442944906821852562041) (49421519157936435889621936001877348238612295201622291723018747962896777849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49421519157936435889621936001877348238612295201622291723018747962896777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49421519157936435889621936001877348238612295201622291723018747962896777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517635419977450913578659253396556126689559219176442944906821852562041 : Int) * 49421519157936435889621936001877348238612295201622291723018747962896777849 = (517635419977450913578659253396556126689559219176442944906821852562041 : Int) * 49421519157936435889621936001877348238612295201622291723018747962896777849 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP2 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 2 q11EdgeS003G017082F02LogP2 q11EdgeS003G017082F02LogP3 q11EdgeS003G017082F02LogP2_exact hBridge19
theorem q11EdgeS003G017082F02LogP4_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F02LogP4 := by
  have hBridge1 : q11EdgeS003G017082F02LogP4 = N3.frac (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521) (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP3 = N3.frac (517635419977450913578659253396556126689559219176442944906821852562041) (49421519157936435889621936001877348238612295201622291723018747962896777849) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (49421519157936435889621936001877348238612295201622291723018747962896777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517635419977450913578659253396556126689559219176442944906821852562041 : Int) * (80292441131854700578281 : Int) * (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 : Int) = (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521 : Int) * 49421519157936435889621936001877348238612295201622291723018747962896777849 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP3 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521) (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521 : Int) * 181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 = (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521 : Int) * 181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP3 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 3 q11EdgeS003G017082F02LogP3 q11EdgeS003G017082F02LogP4 q11EdgeS003G017082F02LogP3_exact hBridge19
theorem q11EdgeS003G017082F02LogP5_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F02LogP5 := by
  have hBridge1 : q11EdgeS003G017082F02LogP5 = N3.frac (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401) (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP4 = N3.frac (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521) (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41562211486302362118750122237067366419417499752958311218706370486726501778754995164129631521 : Int) * (80292441131854700578281 : Int) * (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 : Int) = (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401 : Int) * 181365546116706498540920652892635475595339514522533813643574899290729991465764546640166944541351201 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP4 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401) (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401 : Int) * 665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 = (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401 : Int) * 665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP4 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 4 q11EdgeS003G017082F02LogP4 q11EdgeS003G017082F02LogP5 q11EdgeS003G017082F02LogP4_exact hBridge19
theorem q11EdgeS003G017082F02LogP6_exact : (q11EdgeS003G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F02LogP6 := by
  have hBridge1 : q11EdgeS003G017082F02LogP6 = N3.frac (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681) (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801) := rfl
  have hBridge2 : q11EdgeS003G017082F02LogP5 = N3.frac (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401) (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249) := rfl
  have hBridge3 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hInt4 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge8 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge10 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge9.trans hBridge8
  have hInt11 : (665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3337131419073627669477968470432097542181246769677842104051182761519276965687996008193058191239613444820046145595401 : Int) * (80292441131854700578281 : Int) * (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 : Int) = (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681 : Int) * 665569611753404409850147336703428583394397254224046404515049382116486127898118900682582693904137246168035856141495263242249 * 3669768740558466102953449 := rfl
  have hBridge15 : (q11EdgeS003G017082F02LogP5 * (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681) (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681 : Int) * 2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 = (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681 : Int) * 2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 := rfl
  have hBridge19 : (q11EdgeS003G017082F02LogP5 * (q11EdgeS003G017082F02LogY ^ 2)) = q11EdgeS003G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02LogY ^ 2) 5 q11EdgeS003G017082F02LogP5 q11EdgeS003G017082F02LogP6 q11EdgeS003G017082F02LogP5_exact hBridge19
def q11EdgeS003G017082F02LogPositive : QI := ⟨((435367522867 : Rat) / 137438953472), ((3482940183011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F02LogPositive_exact : logPos q11EdgeS003G017082F02LogArgument q11EdgeS003G017082F02LogK = q11EdgeS003G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082F02LogArgument q11EdgeS003G017082F02LogK q11EdgeS003G017082F02LogDown q11EdgeS003G017082F02LogUp q11EdgeS003G017082F02LogY q11EdgeS003G017082F02LogH0 q11EdgeS003G017082F02LogP6 q11EdgeS003G017082F02LogPositive
    q11EdgeS003G017082F02LogDown_exact q11EdgeS003G017082F02LogUp_exact q11EdgeS003G017082F02LogY_exact q11EdgeS003G017082F02LogH0_exact q11EdgeS003G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02LogDown = N3.frac (816152419117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082F02LogUp = N3.frac (408076209559) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082F02LogY = N3.frac (-283359208659) (1915664046893) := rfl
  have hBridge7 : q11EdgeS003G017082F02LogH0 = N3.frac (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188) (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865) := rfl
  have hBridge8 : q11EdgeS003G017082F02LogP6 = N3.frac (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681) (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816152419117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816152419116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915664046893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915664046892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283359208659 : Int) * 1 < (0 : Int) * 1915664046893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283359208658 rfl
  have hBridge16 : q11EdgeS003G017082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082F02LogY) = N3.frac (283359208659) (1915664046893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283359208659) (1915664046893))
  have hInt18 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283359208659 : Int) * (258138050132493613586410525707699759884304918157667982548899643895488397612623071706101563740455736296830295196442929548622188 : Int) * (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) = (-73145793610320660448216617480841979903980955003418559727917224865432492447828818427886752123377985501087015576881437468553271255449125892 : Int) * 1915664046893 * 256244300525060697792306724630820004606842942876257865738294012114847159240775776762794337153092839774693804614475676348265865 := rfl
  have hBridge22 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0) = N3.frac (-73145793610320660448216617480841979903980955003418559727917224865432492447828818427886752123377985501087015576881437468553271255449125892) (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73145793610320660448216617480841979903980955003418559727917224865432492447828818427886752123377985501087015576881437468553271255449125892 : Int) * (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) = (-146291587220641320896433234961683959807961910006837119455834449730864984895657636855773504246755971002174031153762874937106542510898251784 : Int) * 1 * 490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) = N3.frac (-146291587220641320896433234961683959807961910006837119455834449730864984895657636855773504246755971002174031153762874937106542510898251784) (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4678983680115527916301406888980441701825947851249289281418350259800911697326426952753835036097563764915581073519119654375421073643933493753084949595202097499293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283359208659 : Int) * (267946428015231988359854432636062608023504944405788163378799983352613313568280270937906651686186628883352053533444785661460025355754085681 : Int) * (4678983680115527916301406888980441701825947851249289281418350259800911697326426952753835036097563764915581073519119654375421073643933493753084949595202097499293 : Int) = (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 1915664046893 * 2442486555878278159166382607383790734584900553729436694213533979886693479910730482642024130309452086751353248527879508701717666612875197986457066801 := rfl
  have hBridge32 : ((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) = N3.frac (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779) (4678983680115527916301406888980441701825947851249289281418350259800911697326426952753835036097563764915581073519119654375421073643933493753084949595202097499293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915664046893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283359208659 : Int) * (-283359208659 : Int) * (3669768740558466102953449 : Int) = (80292441131854700578281 : Int) * 1915664046893 * 1915664046893 := rfl
  have hBridge37 : (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) = N3.frac (80292441131854700578281) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082F02LogY ^ 2) = (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogY) := pow_two q11EdgeS003G017082F02LogY
  have hBridge39 : (q11EdgeS003G017082F02LogY ^ 2) = N3.frac (80292441131854700578281) (3669768740558466102953449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3669768740558466102953449 - (80292441131854700578281 : Int) * 1) * (3669768740558466102953449 : Int) = (3589476299426611402375168 : Int) * 1 * 3669768740558466102953449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2)) = N3.frac (3589476299426611402375168) (3669768740558466102953449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4678983680115527916301406888980441701825947851249289281418350259800911697326426952753835036097563764915581073519119654375421073643933493753084949595202097499293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3669768740558466102953449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4576610193323165962632061188229452260285281368094261934256740780462194757343932009927878459426632601144031930349553879263281334013410498192248205085027101310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3589476299426611402375168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 3669768740558466102953449 * (4576610193323165962632061188229452260285281368094261934256740780462194757343932009927878459426632601144031930349553879263281334013410498192248205085027101310976 : Int) = (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 4678983680115527916301406888980441701825947851249289281418350259800911697326426952753835036097563764915581073519119654375421073643933493753084949595202097499293 * (3589476299426611402375168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))) = N3.frac (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779) (4576610193323165962632061188229452260285281368094261934256740780462194757343932009927878459426632601144031930349553879263281334013410498192248205085027101310976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4576610193323165962632061188229452260285281368094261934256740780462194757343932009927878459426632601144031930349553879263281334013410498192248205085027101310976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * (2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 : Int) = (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 1 * 4576610193323165962632061188229452260285281368094261934256740780462194757343932009927878459426632601144031930349553879263281334013410498192248205085027101310976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2)))) = N3.frac (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779) (2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G017082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G017082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408076209559 : Int) * 1099511627776 - (816152419117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816152419117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816152419117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816152419117 : Int) = (1 : Int) * 1099511627776 * (816152419117 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) / q11EdgeS003G017082F02LogDown) = N3.frac (1) (816152419117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146291587220641320896433234961683959807961910006837119455834449730864984895657636855773504246755971002174031153762874937106542510898251784 : Int) * 2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 - (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445) * (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) = (-37507870370889662980560496430098443331991799798460467671797428730108950907658667685208633284670296542565511591188632207561611741403694915376253127581863120669253 : Int) * 490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 * 2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) = N3.frac (-37507870370889662980560496430098443331991799798460467671797428730108950907658667685208633284670296542565511591188632207561611741403694915376253127581863120669253) (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37507870370889662980560496430098443331991799798460467671797428730108950907658667685208633284670296542565511591188632207561611741403694915376253127581863120669253 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) * (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Int) = (7604188762328928220873891032816966202654720095870883326319354992780527867617814017367233165825624929133052930214852225162055605864041246940428602545337926062510575136169359503 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogK : Rat) * L2.lo)) = N3.frac (7604188762328928220873891032816966202654720095870883326319354992780527867617814017367233165825624929133052930214852225162055605864041246940428602545337926062510575136169359503) (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146291587220641320896433234961683959807961910006837119455834449730864984895657636855773504246755971002174031153762874937106542510898251784 : Int) * 2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 + (75925087805401844219951451356188123955120065118397922954205766939838882292335725136487344547810191161773550708539519255301182659368552670774243111779 : Int) * 490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445) * (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) = (-37507870362537903321966293565903783682811106163397260508773657205146316544276390633051703519656688642306390563393541629622264623320564822845712333796696378373563 : Int) * 490877993737103861097272770907814411418205655350789768408043358489797678561349325894220150825757293934131568077701511842632271008591207445 * 2288305096661582981316030594114726130142640684047130967128370390231097378671966004963939229713316300572015965174776939631640667006705249096124102542513550655488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) = N3.frac (-37507870362537903321966293565903783682811106163397260508773657205146316544276390633051703519656688642306390563393541629622264623320564822845712333796696378373563) (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816152419117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37507870362537903321966293565903783682811106163397260508773657205146316544276390633051703519656688642306390563393541629622264623320564822845712333796696378373563 : Int) * 816152419117 + (1 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) * (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) = (-37507870362383695875699636365982915972578211031758134034260549861560746883343732531724876315315855983785096668307421089238818638024922323003071279002864024090043 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 * 816152419117 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) / q11EdgeS003G017082F02LogDown)) = N3.frac (-37507870362383695875699636365982915972578211031758134034260549861560746883343732531724876315315855983785096668307421089238818638024922323003071279002864024090043) (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37507870362383695875699636365982915972578211031758134034260549861560746883343732531724876315315855983785096668307421089238818638024922323003071279002864024090043 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840) * (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Int) = (7604188762491166668167938273373634726047883723115525265927473146479662027474137965479669627245478734868555139135376309271936005449800147597546122534463045082603427312820193137 : Int) * 125856780316387063972381682676309937157845237622592203192060371462710355826958130273016657634232396531460878084612731679740236685368788700286825639838245286051840 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) / q11EdgeS003G017082F02LogDown)) + ((q11EdgeS003G017082F02LogK : Rat) * L2.hi)) = N3.frac (7604188762491166668167938273373634726047883723115525265927473146479662027474137965479669627245478734868555139135376309271936005449800147597546122534463045082603427312820193137) (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3482940182936 : Int) * 2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 ≤ (7604188762328928220873891032816966202654720095870883326319354992780527867617814017367233165825624929133052930214852225162055605864041246940428602545337926062510575136169359503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 842029056018445778829755535829802083539484451931485281359392319358945820472906807999172382048587858731006291792912915134491438866727163771165639650352912383525320358864355328 rfl
  have hInt115 : (7604188762328928220873891032816966202654720095870883326319354992780527867617814017367233165825624929133052930214852225162055605864041246940428602545337926062510575136169359503 : Int) * 1099511627776 < ((3482940182936 : Int)+1) * 2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1558498522647994497743076241290977662665754607947668984846593159284669059649433018070023510938327663490766437787255459494343031603105994727347117457157564416474679641135644671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogK : Rat) * L2.lo))) = N3.frac (3482940182936) 1099511627776 := root129_rdn_cert (3482940182936 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3482940183011 : Int)-1) * 2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 < (7604188762491166668167938273373634726047883723115525265927473146479662027474137965479669627245478734868555139135376309271936005449800147597546122534463045082603427312820193137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586047506830529291943856556571775486424554813673948299987222765164383168095736043995558409207357857368887837526587385815825593886633878252399045606607576595428109265573773311 rfl
  have hInt119 : (7604188762491166668167938273373634726047883723115525265927473146479662027474137965479669627245478734868555139135376309271936005449800147597546122534463045082603427312820193137 : Int) * 1099511627776 ≤ (3482940183011 : Int) * 2400527578666440276572831777120779746205239059879154266205985478643614880122339826069195892986915522221772729580168374628834470469833158498512757107510476800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 814480071835910984628975220549004259780684246205205966218762713479231712026603782073637483779557664852884892053580988813008876583199280246113711500902900204571890734426226688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) / q11EdgeS003G017082F02LogDown)) + ((q11EdgeS003G017082F02LogK : Rat) * L2.hi))) = N3.frac (3482940183011) 1099511627776 := root129_rup_cert (3482940183011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082F02LogPositive.lo = N3.frac (435367522867) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G017082F02LogPositive.hi = N3.frac (3482940183011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3482940182936 : Int) * 137438953472 = (435367522867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogK : Rat) * L2.lo))) = q11EdgeS003G017082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3482940183011 : Int) * 1099511627776 = (3482940183011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082F02LogY * q11EdgeS003G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082F02LogY) * q11EdgeS003G017082F02LogP6) / ((1 : Rat) - (q11EdgeS003G017082F02LogY ^ 2))))) + ((q11EdgeS003G017082F02LogUp - q11EdgeS003G017082F02LogDown) / q11EdgeS003G017082F02LogDown)) + ((q11EdgeS003G017082F02LogK : Rat) * L2.hi))) = q11EdgeS003G017082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082F02LogValue : QI := ⟨((435367522867 : Rat) / 137438953472), ((3482940183011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082F02LogValue_exact : logI q11EdgeS003G017082F02LogArgument = q11EdgeS003G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082F02LogArgument q11EdgeS003G017082F02LogK q11EdgeS003G017082F02LogPositive q11EdgeS003G017082F02LogValue q11EdgeS003G017082F02LogK_exact q11EdgeS003G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02LogArgument = N3.frac (613451013227286849977774473408423936133453881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (613451013227286849977774473408423936133453881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613451013227286849977774473408423936133453880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F02LogPositive.lo = N3.frac (435367522867) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G017082F02LogPositive.hi = N3.frac (3482940183011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082F02LogValue.lo = N3.frac (435367522867) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G017082F02LogValue.hi = N3.frac (3482940183011) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (435367522867 : Int) * 137438953472 = (435367522867 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G017082F02LogPositive.lo = q11EdgeS003G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3482940183011 : Int) * 1099511627776 = (3482940183011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082F02LogPositive.hi = q11EdgeS003G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082F02AtanMagnitude : Rat := ((24724534330619394369109 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082F02AtanReduced : Rat := ((1465747372950000000000 : Rat) / 24724534330619394369109)
def q11EdgeS003G017082F02AtanRatio : Rat := ((1465747372950000000000 : Rat) / 24724534330619394369109)
def q11EdgeS003G017082F02AtanDown : Rat := ((32591236267 : Rat) / 549755813888)
def q11EdgeS003G017082F02AtanUp : Rat := ((65182472535 : Rat) / 1099511627776)
def q11EdgeS003G017082F02AtanIndex : Nat := 0
theorem q11EdgeS003G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082F02AtanArgument = q11EdgeS003G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082F02AtanArgument = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (24724534330619394369109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24724534330619394369109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082F02AtanMagnitude = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24724534330619394369109 : Int) * 1465747372950000000000 = (24724534330619394369109 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082F02AtanArgument = q11EdgeS003G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082F02AtanMagnitude = q11EdgeS003G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G017082F02AtanMagnitude = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (24724534330619394369109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23258786957669394369108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (24724534330619394369109 : Int) = (1465747372950000000000 : Int) * 1 * (24724534330619394369109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082F02AtanMagnitude) = N3.frac (1465747372950000000000) (24724534330619394369109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082F02AtanReduced = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hInt14 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 24724534330619394369109 = (1465747372950000000000 : Int) * 24724534330619394369109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082F02AtanMagnitude) = q11EdgeS003G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082F02AtanIndex_exact : atIdx q11EdgeS003G017082F02AtanReduced = q11EdgeS003G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G017082F02AtanReduced = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24724534330619394369109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24724534330619394369108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1465747372950000000000 : Int) * 8 < (1 : Int) * 24724534330619394369109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12998555347019394369108 rfl
  have hBridge13 : q11EdgeS003G017082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082F02AtanIndex]
theorem q11EdgeS003G017082F02AtanRatio_exact : (q11EdgeS003G017082F02AtanReduced - (q11EdgeS003G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082F02AtanReduced * ((q11EdgeS003G017082F02AtanIndex : Rat) / 4)) = q11EdgeS003G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G017082F02AtanReduced = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 1 - (0 : Int) * 24724534330619394369109) * (24724534330619394369109 : Int) = (1465747372950000000000 : Int) * 24724534330619394369109 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082F02AtanReduced - ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1465747372950000000000) (24724534330619394369109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24724534330619394369109 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082F02AtanReduced * ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082F02AtanReduced * ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1465747372950000000000 : Int) * 1 * (24724534330619394369109 : Int) = (1465747372950000000000 : Int) * 24724534330619394369109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F02AtanReduced - ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F02AtanReduced * ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1465747372950000000000) (24724534330619394369109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082F02AtanRatio = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hInt35 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24724534330619394369109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1465747372950000000000 : Int) * 24724534330619394369109 = (1465747372950000000000 : Int) * 24724534330619394369109 := rfl
  have hBridge38 : ((q11EdgeS003G017082F02AtanReduced - ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082F02AtanReduced * ((q11EdgeS003G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082F02AtanDown_exact : rdn q11EdgeS003G017082F02AtanRatio = q11EdgeS003G017082F02AtanDown := by
  have hBridge1 : q11EdgeS003G017082F02AtanRatio = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hInt2 : 0 < (24724534330619394369109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65182472534 : Int) * 24724534330619394369109 ≤ (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19111502387038349447794 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 < ((65182472534 : Int)+1) * 24724534330619394369109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5613031943581044921314 rfl
  have hBridge5 : (rdn q11EdgeS003G017082F02AtanRatio) = N3.frac (65182472534) 1099511627776 := root129_rdn_cert (65182472534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65182472534 : Int) * 549755813888 = (32591236267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082F02AtanRatio) = q11EdgeS003G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082F02AtanUp_exact : rup q11EdgeS003G017082F02AtanRatio = q11EdgeS003G017082F02AtanUp := by
  have hBridge1 : q11EdgeS003G017082F02AtanRatio = N3.frac (1465747372950000000000) (24724534330619394369109) := rfl
  have hInt2 : 0 < (24724534330619394369109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65182472535 : Int)-1) * 24724534330619394369109 < (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19111502387038349447793 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 ≤ (65182472535 : Int) * 24724534330619394369109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5613031943581044921315 rfl
  have hBridge5 : (rup q11EdgeS003G017082F02AtanRatio) = N3.frac (65182472535) 1099511627776 := root129_rup_cert (65182472535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082F02AtanUp = N3.frac (65182472535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65182472535 : Int) * 1099511627776 = (65182472535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082F02AtanRatio) = q11EdgeS003G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082F02AtanH0 : Rat := ((8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G017082F02AtanH1 : Rat := ((9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G017082F02AtanH2 : Rat := ((19083744696362922752974309957786668118825206307782890149627403487587673037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G017082F02AtanH3 : Rat := ((9018393394453523613513708167626500725489834707855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G017082F02AtanH4 : Rat := ((3314986305807527485584383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082F02AtanP1 : Rat := ((1062188681411416095289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G017082F02AtanP2 : Rat := ((1128244794918522800363649651080847527993521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G017082F02AtanP3 : Rat := ((1198408851023799303842208582653206068822438215955663530710622569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G017082F02AtanP4 : Rat := ((1272936317260739572204862186131646384724765932261944733242249606605005161732217977441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G017082F02AtanP5 : Rat := ((1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G017082F02AtanP6 : Rat := ((1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G017082F02AtanH6_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 6 0 = q11EdgeS003G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082F02AtanH5_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 5 1 = q11EdgeS003G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1062188681411416095289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH6)) = q11EdgeS003G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 5 0 q11EdgeS003G017082F02AtanH6 q11EdgeS003G017082F02AtanH5 q11EdgeS003G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_050306fccebe5e51 : q11EdgeS003G017082F02AtanH4 = N3.frac (3314986305807527485584383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanH4_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 4 2 = q11EdgeS003G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH4 = N3.frac (3314986305807527485584383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_050306fccebe5e51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1062188681411416095289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1062188681411416095289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH5) = N3.frac (-1062188681411416095289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1062188681411416095289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314986305807527485584383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH5)) = N3.frac (3314986305807527485584383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314986305807527485584383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314986305807527485584383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH5)) = q11EdgeS003G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 4 1 q11EdgeS003G017082F02AtanH5 q11EdgeS003G017082F02AtanH4 q11EdgeS003G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca64419d3ddabc6d : q11EdgeS003G017082F02AtanH3 = N3.frac (9018393394453523613513708167626500725489834707855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanH3_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 3 3 = q11EdgeS003G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH3 = N3.frac (9018393394453523613513708167626500725489834707855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca64419d3ddabc6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH4 = N3.frac (3314986305807527485584383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_050306fccebe5e51
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1062188681411416095289 : Int) * (3314986305807527485584383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3521140933062598981655962115071494090178271687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH4) = N3.frac (-3521140933062598981655962115071494090178271687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3521140933062598981655962115071494090178271687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9018393394453523613513708167626500725489834707855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH4)) = N3.frac (9018393394453523613513708167626500725489834707855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9018393394453523613513708167626500725489834707855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9018393394453523613513708167626500725489834707855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH4)) = q11EdgeS003G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 3 2 q11EdgeS003G017082F02AtanH4 q11EdgeS003G017082F02AtanH3 q11EdgeS003G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75dcc650af24a85e : q11EdgeS003G017082F02AtanH2 = N3.frac (19083744696362922752974309957786668118825206307782890149627403487587673037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanH2_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 2 4 = q11EdgeS003G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH2 = N3.frac (19083744696362922752974309957786668118825206307782890149627403487587673037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75dcc650af24a85e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH3 = N3.frac (9018393394453523613513708167626500725489834707855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ca64419d3ddabc6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1062188681411416095289 : Int) * (9018393394453523613513708167626500725489834707855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9579235388104013158966658489049287073853552614684276256622732156795095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH3) = N3.frac (-9579235388104013158966658489049287073853552614684276256622732156795095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9579235388104013158966658489049287073853552614684276256622732156795095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19083744696362922752974309957786668118825206307782890149627403487587673037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH3)) = N3.frac (19083744696362922752974309957786668118825206307782890149627403487587673037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19083744696362922752974309957786668118825206307782890149627403487587673037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19083744696362922752974309957786668118825206307782890149627403487587673037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH3)) = q11EdgeS003G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 2 3 q11EdgeS003G017082F02AtanH3 q11EdgeS003G017082F02AtanH2 q11EdgeS003G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_706a570671bac8c9 : q11EdgeS003G017082F02AtanH1 = N3.frac (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanH1_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 1 5 = q11EdgeS003G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH1 = N3.frac (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_706a570671bac8c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH2 = N3.frac (19083744696362922752974309957786668118825206307782890149627403487587673037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75dcc650af24a85e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062188681411416095289 : Int) * (19083744696362922752974309957786668118825206307782890149627403487587673037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-20270537615421838142756467720010811602281478575925197575458513748058477596125315215932168022693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH2) = N3.frac (-20270537615421838142756467720010811602281478575925197575458513748058477596125315215932168022693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-20270537615421838142756467720010811602281478575925197575458513748058477596125315215932168022693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH2)) = N3.frac (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH2)) = q11EdgeS003G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 1 4 q11EdgeS003G017082F02AtanH2 q11EdgeS003G017082F02AtanH1 q11EdgeS003G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f23513b89c9c645 : q11EdgeS003G017082F02AtanH0 = N3.frac (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanH0_exact : hsum (-q11EdgeS003G017082F02AtanDown ^ 2) 0 6 = q11EdgeS003G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge8 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (-1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082F02AtanH0 = N3.frac (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f23513b89c9c645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082F02AtanH1 = N3.frac (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_706a570671bac8c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062188681411416095289 : Int) * (9616702222105871697662907870662148142952889315650379291834045615293596925828249041332978810148187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-10214752252824870978671642246375236835706895375236209341668405428740727196827165790301103616989323873805491343002591043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH1) = N3.frac (-10214752252824870978671642246375236835706895375236209341668405428740727196827165790301103616989323873805491343002591043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-10214752252824870978671642246375236835706895375236209341668405428740727196827165790301103616989323873805491343002591043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH1)) = N3.frac (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082F02AtanDown ^ 2)) * q11EdgeS003G017082F02AtanH1)) = q11EdgeS003G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082F02AtanDown ^ 2) 0 5 q11EdgeS003G017082F02AtanH1 q11EdgeS003G017082F02AtanH0 q11EdgeS003G017082F02AtanH1_exact hBridge33
theorem q11EdgeS003G017082F02AtanP0_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_236a3f95027390b7 : q11EdgeS003G017082F02AtanP1 = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP1_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP1 = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_236a3f95027390b7
  have hBridge2 : q11EdgeS003G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP0 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1062188681411416095289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1062188681411416095289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP0 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 0 q11EdgeS003G017082F02AtanP0 q11EdgeS003G017082F02AtanP1 q11EdgeS003G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4c7852eae7e14d8 : q11EdgeS003G017082F02AtanP2 = N3.frac (1128244794918522800363649651080847527993521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP2_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP2 = N3.frac (1128244794918522800363649651080847527993521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4c7852eae7e14d8
  have hBridge2 : q11EdgeS003G017082F02AtanP1 = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_236a3f95027390b7
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1062188681411416095289 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1128244794918522800363649651080847527993521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP1 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1128244794918522800363649651080847527993521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128244794918522800363649651080847527993521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1128244794918522800363649651080847527993521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP1 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 1 q11EdgeS003G017082F02AtanP1 q11EdgeS003G017082F02AtanP2 q11EdgeS003G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5bbecbe3b7acf716 : q11EdgeS003G017082F02AtanP3 = N3.frac (1198408851023799303842208582653206068822438215955663530710622569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP3_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP3 = N3.frac (1198408851023799303842208582653206068822438215955663530710622569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bbecbe3b7acf716
  have hBridge2 : q11EdgeS003G017082F02AtanP2 = N3.frac (1128244794918522800363649651080847527993521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4c7852eae7e14d8
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128244794918522800363649651080847527993521 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1198408851023799303842208582653206068822438215955663530710622569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP2 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1198408851023799303842208582653206068822438215955663530710622569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1198408851023799303842208582653206068822438215955663530710622569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1198408851023799303842208582653206068822438215955663530710622569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP2 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 2 q11EdgeS003G017082F02AtanP2 q11EdgeS003G017082F02AtanP3 q11EdgeS003G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eceff1f9473faf09 : q11EdgeS003G017082F02AtanP4 = N3.frac (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP4_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP4 = N3.frac (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eceff1f9473faf09
  have hBridge2 : q11EdgeS003G017082F02AtanP3 = N3.frac (1198408851023799303842208582653206068822438215955663530710622569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bbecbe3b7acf716
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1198408851023799303842208582653206068822438215955663530710622569 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP3 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP3 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 3 q11EdgeS003G017082F02AtanP3 q11EdgeS003G017082F02AtanP4 q11EdgeS003G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb9de1a2fe840798 : q11EdgeS003G017082F02AtanP5 = N3.frac (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP5_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP5 = N3.frac (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb9de1a2fe840798
  have hBridge2 : q11EdgeS003G017082F02AtanP4 = N3.frac (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eceff1f9473faf09
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1272936317260739572204862186131646384724765932261944733242249606605005161732217977441 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP4 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP4 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 4 q11EdgeS003G017082F02AtanP4 q11EdgeS003G017082F02AtanP5 q11EdgeS003G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_367607cc8f2579af : q11EdgeS003G017082F02AtanP6 = N3.frac (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanP6_exact : (q11EdgeS003G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G017082F02AtanP6 = N3.frac (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_367607cc8f2579af
  have hBridge2 : q11EdgeS003G017082F02AtanP5 = N3.frac (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cb9de1a2fe840798
  have hBridge3 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591236267 : Int) * (32591236267 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1062188681411416095289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082F02AtanDown ^ 2) = (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanDown) := pow_two q11EdgeS003G017082F02AtanDown
  have hBridge10 : (q11EdgeS003G017082F02AtanDown ^ 2) = N3.frac (1062188681411416095289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1352098548351888988483759994570798642747867956939427077523183136792584370810263856066102593029185308375449 : Int) * (1062188681411416095289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082F02AtanP5 * (q11EdgeS003G017082F02AtanDown ^ 2)) = N3.frac (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082F02AtanP5 * (q11EdgeS003G017082F02AtanDown ^ 2)) = q11EdgeS003G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082F02AtanDown ^ 2) 5 q11EdgeS003G017082F02AtanP5 q11EdgeS003G017082F02AtanP6 q11EdgeS003G017082F02AtanP5_exact hBridge19
def q11EdgeS003G017082F02AtanSeries : QI := ⟨((1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Rat) / (45045 * 2 ^ 507)), ((1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F02AtanShifted : QI := ⟨((1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Rat) / (45045 * 2 ^ 507)), ((1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082F02AtanPositive : QI := ⟨((544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Rat) / (859165191650390625 * 2 ^ 507)), ((544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G017082F02AtanValue : QI := ⟨((415500638505 : Rat) / 274877906944), ((831001277011 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fa92092639241d42 : q11EdgeS003G017082F02AtanSeries.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6aa4ecd5b9aa508 : q11EdgeS003G017082F02AtanSeries.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanSeries_exact : atser q11EdgeS003G017082F02AtanRatio = q11EdgeS003G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082F02AtanRatio q11EdgeS003G017082F02AtanDown q11EdgeS003G017082F02AtanUp q11EdgeS003G017082F02AtanH0 q11EdgeS003G017082F02AtanP6 q11EdgeS003G017082F02AtanSeries
    q11EdgeS003G017082F02AtanDown_exact q11EdgeS003G017082F02AtanUp_exact q11EdgeS003G017082F02AtanH0_exact q11EdgeS003G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02AtanDown = N3.frac (32591236267) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082F02AtanUp = N3.frac (65182472535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082F02AtanH0 = N3.frac (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f23513b89c9c645
  have hBridge7 : q11EdgeS003G017082F02AtanP6 = N3.frac (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_367607cc8f2579af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32591236267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32591236267 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32591236267 : Int) * (8727574141859614839136328290361472560578776085243181243742545139896790532850394259396926581066289568631472331787436925117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (284442430895106481967911273534046931055860361659849852065516203974288868251136024272105719137183972120305826617357771248848133618239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) = N3.frac (284442430895106481967911273534046931055860361659849852065516203974288868251136024272105719137183972120305826617357771248848133618239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32591236267 : Int) * (1436183774212182793744848552542908197012293897805243556543815722318502466925424879866674986846874382304441716081401575572159761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) = N3.frac (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat)) = N3.frac (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((284442430895106481967911273534046931055860361659849852065516203974288868251136024272105719137183972120305826617357771248848133618239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) - ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat))) = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((284442430895106481967911273534046931055860361659849852065516203974288868251136024272105719137183972120305826617357771248848133618239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (46807004708181031220730488890058884704118653927013045502798872143791578925188875329094895956025600344153743892339892153978314478221252187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1117576846434893563098938221230574714587353074315815555181291765836523177685416684026487071912489560602370817353982772463604283239266201307868871446022346163 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) + ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat))) = N3.frac (1117576846434893563098938221230574714587353074315815555181291765836523177685416684026487071912489560602370817353982772463604283239266201307868871446022346163) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65182472535 : Int) * 549755813888 - (32591236267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G017082F02AtanUp - q11EdgeS003G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1117576846434893563098938221230574714587353074315815555181291765836523177685416684026487071912489560602370817353982772463604283239266201307868871446022346163 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) + ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F02AtanUp - q11EdgeS003G017082F02AtanDown)) = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082F02AtanSeries.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa92092639241d42
  have hBridge52 : q11EdgeS003G017082F02AtanSeries.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6aa4ecd5b9aa508
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) - ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat))) = q11EdgeS003G017082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanH0) + ((q11EdgeS003G017082F02AtanDown * q11EdgeS003G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G017082F02AtanUp - q11EdgeS003G017082F02AtanDown)) = q11EdgeS003G017082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04e953c304dc314d : q11EdgeS003G017082F02AtanShifted.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76c012707fa7a2c9 : q11EdgeS003G017082F02AtanShifted.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanShifted_exact : atanS q11EdgeS003G017082F02AtanReduced = q11EdgeS003G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082F02AtanReduced q11EdgeS003G017082F02AtanRatio q11EdgeS003G017082F02AtanIndex q11EdgeS003G017082F02AtanSeries q11EdgeS003G017082F02AtanShifted
    q11EdgeS003G017082F02AtanIndex_exact q11EdgeS003G017082F02AtanRatio_exact q11EdgeS003G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02AtanSeries.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa92092639241d42
  have hBridge5 : q11EdgeS003G017082F02AtanSeries.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6aa4ecd5b9aa508
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082F02AtanSeries.lo) = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082F02AtanSeries.hi) = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082F02AtanShifted.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04e953c304dc314d
  have hBridge17 : q11EdgeS003G017082F02AtanShifted.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76c012707fa7a2c9
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082F02AtanSeries.lo) = q11EdgeS003G017082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082F02AtanSeries.hi) = q11EdgeS003G017082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3528888c921a5a57 : q11EdgeS003G017082F02AtanPositive.lo = N3.frac (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_641b6543871c6cd5 : q11EdgeS003G017082F02AtanPositive.hi = N3.frac (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082F02AtanPositive_exact : atanP q11EdgeS003G017082F02AtanMagnitude = q11EdgeS003G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082F02AtanMagnitude q11EdgeS003G017082F02AtanReduced q11EdgeS003G017082F02AtanShifted q11EdgeS003G017082F02AtanPositive
    q11EdgeS003G017082F02AtanReduced_exact q11EdgeS003G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02AtanMagnitude = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (24724534330619394369109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23258786957669394369108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082F02AtanShifted.lo = N3.frac (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04e953c304dc314d
  have hBridge24 : q11EdgeS003G017082F02AtanShifted.hi = N3.frac (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76c012707fa7a2c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1117576846452058988324644260056573743788528999150098465744810274807525463482087200380873832454276570906630460400966952653101812698290304587223551720878527923 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F02AtanShifted.hi) = N3.frac (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1117576846434893238726395593536028354925065066207744555639020051636117843289232727550845120353583529974741842096572387478159109323813574238149537372744690253 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F02AtanShifted.lo) = N3.frac (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082F02AtanPositive.lo = N3.frac (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3528888c921a5a57
  have hBridge46 : q11EdgeS003G017082F02AtanPositive.hi = N3.frac (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_641b6543871c6cd5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082F02AtanShifted.hi) = q11EdgeS003G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082F02AtanShifted.lo) = q11EdgeS003G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082F02AtanValue_exact : atanI q11EdgeS003G017082F02AtanArgument = q11EdgeS003G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082F02AtanArgument q11EdgeS003G017082F02AtanMagnitude q11EdgeS003G017082F02AtanPositive q11EdgeS003G017082F02AtanValue
    q11EdgeS003G017082F02AtanMagnitude_exact q11EdgeS003G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02AtanArgument = N3.frac (24724534330619394369109) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (24724534330619394369109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24724534330619394369109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082F02AtanPositive.lo = N3.frac (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3528888c921a5a57
  have hBridge10 : q11EdgeS003G017082F02AtanPositive.hi = N3.frac (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_641b6543871c6cd5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1662002554020 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306301537995177029086768144945562588298989923277890964874715997433610132709110606714533780024428716789668864353747516783185064778889494138137878319033425742201263275114496 rfl
  have hInt13 : (544147120780513326302352058098051763173697376302390432898551008288067331197249048518336139308959564952780072724843692935790855085185370970418344047770473491299833245413721 : Int) * 1099511627776 < ((1662002554020 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53683520434221678273447015927482342881670821263148716380837859196981534427238429722763342311558472563020810173903712217328097626162770339614034584441774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G017082F02AtanPositive.lo) = N3.frac (1662002554020) 1099511627776 := root129_rdn_cert (1662002554020 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1662002554022 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306308342559480984479234231043131013663139739418804028470513705693380981338847179926506247406670797666965312029005489473005376025855726719024016600155967210190240871350271 rfl
  have hInt17 : (544147120780840736994426196542522391599404243064060686662612237104831665425686670264830404561845080599518266907087795241024127359466936333809925331218575650595025915399847 : Int) * 1099511627776 ≤ (1662002554022 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53676715869917722880980929829913917517521005122235652785040150937210685797501856510790874929316391685724362498645739527507786379196537758727896303319232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G017082F02AtanPositive.hi) = N3.frac (1662002554022) 1099511627776 := root129_rup_cert (1662002554022 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082F02AtanValue.lo = N3.frac (415500638505) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G017082F02AtanValue.hi = N3.frac (831001277011) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662002554020 : Int) * 274877906944 = (415500638505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082F02AtanPositive.lo) = q11EdgeS003G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662002554022 : Int) * 549755813888 = (831001277011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082F02AtanPositive.hi) = q11EdgeS003G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082F02 : EV := ⟨⟨((3602603070559 : Rat) / 1099511627776), ((3602603070743 : Rat) / 1099511627776)⟩, ⟨((435367522867 : Rat) / 274877906944), ((3482940183011 : Rat) / 2199023255552)⟩, ⟨((415500638505 : Rat) / 274877906944), ((831001277011 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G017082F02AtU_exact : edge q11EdgeS003G017082F02U q11EdgeS003G017082Y = q11EdgeS003G017082F02 := by
  refine q11Edge082_exact q11EdgeS003G017082F02U q11EdgeS003G017082Y q11EdgeS003G017082F02LogArgument q11EdgeS003G017082F02AtanArgument q11EdgeS003G017082F02LogValue q11EdgeS003G017082F02AtanValue q11EdgeS003G017082F02
    q11EdgeS003G017082F02LogArgument_exact q11EdgeS003G017082F02AtanArgument_exact q11EdgeS003G017082F02LogValue_exact q11EdgeS003G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082F02U = N3.frac (24724534330619394369109) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (24724534330619394369109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24724534330619394369109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082F02LogValue.lo = N3.frac (435367522867) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G017082F02LogValue.hi = N3.frac (3482940183011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (435367522867 : Int) * (274877906944 : Int) = (435367522867 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) = N3.frac (435367522867) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3482940183011 : Int) * (2199023255552 : Int) = (3482940183011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) = N3.frac (3482940183011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082F02AtanValue.lo = N3.frac (415500638505) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G017082F02AtanValue.hi = N3.frac (831001277011) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((435367522867 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (160489615923 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (160489615923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24724534330619394369109 : Int) * (160489615923 : Int) * (1396912061665069033651196395520000 : Int) = (3968031018596134500993172305722607 : Int) * 5081936475708313205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (3968031018596134500993172305722607) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (415500638505 : Int) * (2182675096351670365079994368 : Int) = (951592139605861508499609375 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.lo) = N3.frac (951592139605861508499609375) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3968031018596134500993172305722607 : Int) * 2182675096351670365079994368 + (951592139605861508499609375 : Int) * 1396912061665069033651196395520000) * (1396912061665069033651196395520000 : Int) = (4577049987943885866432922305722607 : Int) * 1396912061665069033651196395520000 * 2182675096351670365079994368 := rfl
  have hBridge57 : ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.lo)) = N3.frac (4577049987943885866432922305722607) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3482940183011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1283916927459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (1283916927459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24724534330619394369109 : Int) * (1283916927459 : Int) * (11175296493320552269209571164160000 : Int) = (31744248150623416082741833023464031 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (31744248150623416082741833023464031) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (831001277011 : Int) * (4365350192703340730159988736 : Int) = (1903184279214013247269453125 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.hi) = N3.frac (1903184279214013247269453125) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31744248150623416082741833023464031 : Int) * 4365350192703340730159988736 + (1903184279214013247269453125 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (36616399905411289995751633023464031 : Int) * 11175296493320552269209571164160000 * 4365350192703340730159988736 := rfl
  have hBridge77 : ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.hi)) = N3.frac (36616399905411289995751633023464031) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1396912061665069033651196395520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3602603070559 : Int) * 1396912061665069033651196395520000 ≤ (4577049987943885866432922305722607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822269483915489597297710996652032 rfl
  have hInt80 : (4577049987943885866432922305722607 : Int) * 1099511627776 < ((3602603070559 : Int)+1) * 1396912061665069033651196395520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574642577749579436353485398867967 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.lo))) = N3.frac (3602603070559) 1099511627776 := root129_rdn_cert (3602603070559 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3602603070743 : Int)-1) * 11175296493320552269209571164160000 < (36616399905411289995751633023464031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6813796803144817099341351989805055 rfl
  have hInt84 : (36616399905411289995751633023464031 : Int) * 1099511627776 ≤ (3602603070743 : Int) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4361499690175735169868219174354944 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.hi))) = N3.frac (3602603070743) 1099511627776 := root129_rup_cert (3602603070743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082F02.g.lo = N3.frac (3602603070559) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3602603070559 : Int) * 1099511627776 = (3602603070559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.lo))) = q11EdgeS003G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082F02.g.hi = N3.frac (3602603070743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3602603070743 : Int) * 1099511627776 = (3602603070743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082F02AtanValue.hi))) = q11EdgeS003G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082F02.l.lo = N3.frac (435367522867) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (435367522867 : Int) * 274877906944 = (435367522867 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.lo) = q11EdgeS003G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082F02.l.hi = N3.frac (3482940183011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3482940183011 : Int) * 2199023255552 = (3482940183011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082F02LogValue.hi) = q11EdgeS003G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082F02.a.lo = N3.frac (415500638505) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415500638505 : Int) * 274877906944 = (415500638505 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G017082F02AtanValue.lo = q11EdgeS003G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082F02.a.hi = N3.frac (831001277011) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831001277011 : Int) * 549755813888 = (831001277011 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G017082F02AtanValue.hi = q11EdgeS003G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082F02_exact : edge (q11EdgeS003G017082X + frequencyEdge 2) q11EdgeS003G017082Y = q11EdgeS003G017082F02 := by
  rw [q11EdgeS003G017082F02U_exact]
  exact q11EdgeS003G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
