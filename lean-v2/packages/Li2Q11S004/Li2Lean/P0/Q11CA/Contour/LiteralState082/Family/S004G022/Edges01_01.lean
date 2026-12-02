/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P01U : Rat := ((4864758040417383514447 : Rat) / 2906972504917396202500)
def q11EdgeS004G022082P01LogArgument : Rat := ((29001382074398874779338832805892129057715809 : Rat) / 8450489144345721088724647912361421006250000)
def q11EdgeS004G022082P01AtanArgument : Rat := ((4864758040417383514447 : Rat) / 2309872568475000000000)
theorem q11EdgeS004G022082P01U_exact : q11EdgeS004G022082X - pinnedEdge 1 = q11EdgeS004G022082P01U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (12 : Int) * 5813945009834792405000) * (2906972504917396202500 : Int) = (4864758040417383514447 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 1) = N3.frac (4864758040417383514447) (2906972504917396202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P01U = N3.frac (4864758040417383514447) (2906972504917396202500) := rfl
  have hInt9 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4864758040417383514447 : Int) * 2906972504917396202500 = (4864758040417383514447 : Int) * 2906972504917396202500 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 1) = q11EdgeS004G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P01LogArgument_exact : q11EdgeS004G022082P01U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P01LogArgument := by
  have hBridge1 : q11EdgeS004G022082P01U = N3.frac (4864758040417383514447) (2906972504917396202500) := rfl
  have hInt2 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4864758040417383514447 : Int) * (4864758040417383514447 : Int) * (8450489144345721088724647912361421006250000 : Int) = (23665870791805581215513207805892129057715809 : Int) * 2906972504917396202500 * 2906972504917396202500 := rfl
  have hBridge6 : (q11EdgeS004G022082P01U * q11EdgeS004G022082P01U) = N3.frac (23665870791805581215513207805892129057715809) (8450489144345721088724647912361421006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01U ^ 2) = (q11EdgeS004G022082P01U * q11EdgeS004G022082P01U) := pow_two q11EdgeS004G022082P01U
  have hBridge8 : (q11EdgeS004G022082P01U ^ 2) = N3.frac (23665870791805581215513207805892129057715809) (8450489144345721088724647912361421006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23665870791805581215513207805892129057715809 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 8450489144345721088724647912361421006250000) * (8450489144345721088724647912361421006250000 : Int) = (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P01U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P01LogArgument = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := rfl
  have hInt23 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 = (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P01U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P01AtanArgument_exact : q11EdgeS004G022082P01U / q11EdgeS004G022082Y = q11EdgeS004G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P01U = N3.frac (4864758040417383514447) (2906972504917396202500) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4864758040417383514447 : Int) * 1162789001966958481 * (2309872568475000000000 : Int) = (4864758040417383514447 : Int) * 2906972504917396202500 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P01U / q11EdgeS004G022082Y) = N3.frac (4864758040417383514447) (2309872568475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P01AtanArgument = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hInt10 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4864758040417383514447 : Int) * 2309872568475000000000 = (4864758040417383514447 : Int) * 2309872568475000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P01U / q11EdgeS004G022082Y) = q11EdgeS004G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P01LogK : Int := 2
def q11EdgeS004G022082P01LogDown : Rat := ((471679157675 : Rat) / 549755813888)
def q11EdgeS004G022082P01LogUp : Rat := ((943358315351 : Rat) / 1099511627776)
def q11EdgeS004G022082P01LogY : Rat := ((-78076656213 : Rat) / 1021434971563)
theorem q11EdgeS004G022082P01LogK_exact : logRed q11EdgeS004G022082P01LogArgument = q11EdgeS004G022082P01LogK := by
  have hBridge1 : q11EdgeS004G022082P01LogArgument = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := rfl
  have hInt2 : (8450489144345721088724647912361421006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36590118455441695023736753480095130922911 : Int) * 29001382074398874779338832805892129057715809 + (125574270003507449496944132748560982563156 : Int) * 8450489144345721088724647912361421006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P01LogArgument.num = (29001382074398874779338832805892129057715809 : Int) ∧ q11EdgeS004G022082P01LogArgument.den = (8450489144345721088724647912361421006250000 : Nat) := N3.canonical hInt2 (-36590118455441695023736753480095130922911) (125574270003507449496944132748560982563156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 29001382074398874779338832805892129057715809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (29001382074398874779338832805892129057715809 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 29001382074398874779338832805892129057715809 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8450489144345721088724647912361421006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8450489144345721088724647912361421006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8450489144345721088724647912361421006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29001382074398874779338832805892129057715809 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P01LogArgument / pow2z (2 : Int)) = N3.frac (29001382074398874779338832805892129057715809) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (29001382074398874779338832805892129057715809 : Int) * 3 ≤ (4 : Int) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48203680086334913081577868180106348926852573 rfl
  have hBridge42 : (q11EdgeS004G022082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt45 : (2 : Int) * 33801956577382884354898591649445684025000000 ≤ (29001382074398874779338832805892129057715809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19400233068430855628219315118785019123147427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29001382074398874779338832805892129057715809 : Int) - (Nat.log2 8450489144345721088724647912361421006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G022082P01LogDown_exact : rdn (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK) = q11EdgeS004G022082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogArgument = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := rfl
  have hInt10 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29001382074398874779338832805892129057715809 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK) = N3.frac (29001382074398874779338832805892129057715809) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33801956577382884354898591649445684025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (943358315350 : Int) * 33801956577382884354898591649445684025000000 ≤ (29001382074398874779338832805892129057715809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2244648372625932945706020962970922248710784 rfl
  have hInt18 : (29001382074398874779338832805892129057715809 : Int) * 1099511627776 < ((943358315350 : Int)+1) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31557308204756951409192570686474761776289215 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK)) = N3.frac (943358315350) 1099511627776 := root129_rdn_cert (943358315350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P01LogDown = N3.frac (471679157675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (943358315350 : Int) * 549755813888 = (471679157675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK)) = q11EdgeS004G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P01LogUp_exact : rup (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK) = q11EdgeS004G022082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogArgument = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := rfl
  have hInt10 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29001382074398874779338832805892129057715809 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (29001382074398874779338832805892129057715809 : Int) * 8450489144345721088724647912361421006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK) = N3.frac (29001382074398874779338832805892129057715809) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33801956577382884354898591649445684025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((943358315351 : Int)-1) * 33801956577382884354898591649445684025000000 < (29001382074398874779338832805892129057715809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2244648372625932945706020962970922248710783 rfl
  have hInt18 : (29001382074398874779338832805892129057715809 : Int) * 1099511627776 ≤ (943358315351 : Int) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31557308204756951409192570686474761776289216 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK)) = N3.frac (943358315351) 1099511627776 := root129_rup_cert (943358315351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P01LogUp = N3.frac (943358315351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (943358315351 : Int) * 1099511627776 = (943358315351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P01LogArgument / pow2z q11EdgeS004G022082P01LogK)) = q11EdgeS004G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P01LogY_exact : logCoordinate q11EdgeS004G022082P01LogDown = q11EdgeS004G022082P01LogY := by
  have hBridge1 : q11EdgeS004G022082P01LogDown = N3.frac (471679157675) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471679157675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-78076656213 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P01LogDown - (1 : Rat)) = N3.frac (-78076656213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((471679157675 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1021434971563 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P01LogDown + (1 : Rat)) = N3.frac (1021434971563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78076656213 : Int) * 549755813888 * (1021434971563 : Int) = (-78076656213 : Int) * 549755813888 * (1021434971563 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P01LogDown - (1 : Rat)) / (q11EdgeS004G022082P01LogDown + (1 : Rat))) = N3.frac (-78076656213) (1021434971563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P01LogDown = ((q11EdgeS004G022082P01LogDown - (1 : Rat)) / (q11EdgeS004G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P01LogDown = N3.frac (-78076656213) (1021434971563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt23 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78076656213 : Int) * 1021434971563 = (-78076656213 : Int) * 1021434971563 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P01LogDown = q11EdgeS004G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P01LogH0 : Rat := ((476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188 : Rat) / 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865)
def q11EdgeS004G022082P01LogH1 : Rat := ((457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401 : Rat) / 1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755)
def q11EdgeS004G022082P01LogH2 : Rat := ((87815672174738001060399876771967964917356489942425450369914916175431912288 : Rat) / 437245217110258439118297751264726529055248239308756134567146915505033695465)
def q11EdgeS004G022082P01LogH3 : Rat := ((12028572935374104163813443455961944764100978413831 : Rat) / 83817290423502243907725664033968165970685315911997)
def q11EdgeS004G022082P01LogH4 : Rat := ((11531487090659599728804980 : Rat) / 103289610712058755247633931)
def q11EdgeS004G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P01LogP1 : Rat := ((6095964245402991501369 : Rat) / 1043329401131906618662969)
def q11EdgeS004G022082P01LogP2 : Rat := ((37160780081231663591930987252985640728874161 : Rat) / 1088536239266262907892541091350235921697211894961)
def q11EdgeS004G022082P01LogP3 : Rat := ((226530786706471895375258346691365039288547708945500878610460226409 : Rat) / 1135701862624047893813760392895393581961683738464301648226355624688399209)
def q11EdgeS004G022082P01LogP4 : Rat := ((1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921 : Rat) / 1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521)
def q11EdgeS004G022082P01LogP5 : Rat := ((8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849 : Rat) / 1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849)
def q11EdgeS004G022082P01LogP6 : Rat := ((51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281 : Rat) / 1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681)
theorem q11EdgeS004G022082P01LogH6_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 6 0 = q11EdgeS004G022082P01LogH6 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P01LogH5_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 5 1 = q11EdgeS004G022082P01LogH5 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1043329401131906618662969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH6)) = q11EdgeS004G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 5 0 q11EdgeS004G022082P01LogH6 q11EdgeS004G022082P01LogH5 q11EdgeS004G022082P01LogH6_exact hBridge32
theorem q11EdgeS004G022082P01LogH4_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 4 2 = q11EdgeS004G022082P01LogH4 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH4 = N3.frac (11531487090659599728804980) (103289610712058755247633931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11476623412450972805292659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (1 : Int) * (11476623412450972805292659 : Int) = (6095964245402991501369 : Int) * 1043329401131906618662969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH5) = N3.frac (6095964245402991501369) (11476623412450972805292659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11476623412450972805292659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103289610712058755247633931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11476623412450972805292659 + (6095964245402991501369 : Int) * 9) * (103289610712058755247633931 : Int) = (11531487090659599728804980 : Int) * 9 * 11476623412450972805292659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH5)) = N3.frac (11531487090659599728804980) (103289610712058755247633931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103289610712058755247633931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103289610712058755247633931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11531487090659599728804980 : Int) * 103289610712058755247633931 = (11531487090659599728804980 : Int) * 103289610712058755247633931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH5)) = q11EdgeS004G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 4 1 q11EdgeS004G022082P01LogH5 q11EdgeS004G022082P01LogH4 q11EdgeS004G022082P01LogH5_exact hBridge32
theorem q11EdgeS004G022082P01LogH3_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 3 3 = q11EdgeS004G022082P01LogH3 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH3 = N3.frac (12028572935374104163813443455961944764100978413831) (83817290423502243907725664033968165970685315911997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH4 = N3.frac (11531487090659599728804980) (103289610712058755247633931) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103289610712058755247633931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11973898631928891986817952004852595138669330844571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (11531487090659599728804980 : Int) * (11973898631928891986817952004852595138669330844571 : Int) = (7810614777887453856498778729907089347378224180 : Int) * 1043329401131906618662969 * 103289610712058755247633931 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH4) = N3.frac (7810614777887453856498778729907089347378224180) (11973898631928891986817952004852595138669330844571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11973898631928891986817952004852595138669330844571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83817290423502243907725664033968165970685315911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11973898631928891986817952004852595138669330844571 + (7810614777887453856498778729907089347378224180 : Int) * 7) * (83817290423502243907725664033968165970685315911997 : Int) = (12028572935374104163813443455961944764100978413831 : Int) * 7 * 11973898631928891986817952004852595138669330844571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH4)) = N3.frac (12028572935374104163813443455961944764100978413831) (83817290423502243907725664033968165970685315911997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83817290423502243907725664033968165970685315911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83817290423502243907725664033968165970685315911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12028572935374104163813443455961944764100978413831 : Int) * 83817290423502243907725664033968165970685315911997 = (12028572935374104163813443455961944764100978413831 : Int) * 83817290423502243907725664033968165970685315911997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH4)) = q11EdgeS004G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 3 2 q11EdgeS004G022082P01LogH4 q11EdgeS004G022082P01LogH3 q11EdgeS004G022082P01LogH4_exact hBridge32
theorem q11EdgeS004G022082P01LogH2_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 2 4 = q11EdgeS004G022082P01LogH2 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH2 = N3.frac (87815672174738001060399876771967964917356489942425450369914916175431912288) (437245217110258439118297751264726529055248239308756134567146915505033695465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH3 = N3.frac (12028572935374104163813443455961944764100978413831) (83817290423502243907725664033968165970685315911997) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83817290423502243907725664033968165970685315911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87449043422051687823659550252945305811049647861751226913429383101006739093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (12028572935374104163813443455961944764100978413831 : Int) * (87449043422051687823659550252945305811049647861751226913429383101006739093 : Int) = (73325750537262647348065303804531821261368416134844691297106614885034639 : Int) * 1043329401131906618662969 * 83817290423502243907725664033968165970685315911997 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH3) = N3.frac (73325750537262647348065303804531821261368416134844691297106614885034639) (87449043422051687823659550252945305811049647861751226913429383101006739093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87449043422051687823659550252945305811049647861751226913429383101006739093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437245217110258439118297751264726529055248239308756134567146915505033695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87449043422051687823659550252945305811049647861751226913429383101006739093 + (73325750537262647348065303804531821261368416134844691297106614885034639 : Int) * 5) * (437245217110258439118297751264726529055248239308756134567146915505033695465 : Int) = (87815672174738001060399876771967964917356489942425450369914916175431912288 : Int) * 5 * 87449043422051687823659550252945305811049647861751226913429383101006739093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH3)) = N3.frac (87815672174738001060399876771967964917356489942425450369914916175431912288) (437245217110258439118297751264726529055248239308756134567146915505033695465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437245217110258439118297751264726529055248239308756134567146915505033695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437245217110258439118297751264726529055248239308756134567146915505033695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87815672174738001060399876771967964917356489942425450369914916175431912288 : Int) * 437245217110258439118297751264726529055248239308756134567146915505033695465 = (87815672174738001060399876771967964917356489942425450369914916175431912288 : Int) * 437245217110258439118297751264726529055248239308756134567146915505033695465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH3)) = q11EdgeS004G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 2 3 q11EdgeS004G022082P01LogH3 q11EdgeS004G022082P01LogH2 q11EdgeS004G022082P01LogH3_exact hBridge32
theorem q11EdgeS004G022082P01LogH1_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 1 5 = q11EdgeS004G022082P01LogH1 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH1 = N3.frac (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401) (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH2 = N3.frac (87815672174738001060399876771967964917356489942425450369914916175431912288) (437245217110258439118297751264726529055248239308756134567146915505033695465) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (437245217110258439118297751264726529055248239308756134567146915505033695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (87815672174738001060399876771967964917356489942425450369914916175431912288 : Int) * (456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585 : Int) = (535321197763233216280395318565871192813457502042544665921517333311533093237949232284975839922272 : Int) * 1043329401131906618662969 * 437245217110258439118297751264726529055248239308756134567146915505033695465 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH2) = N3.frac (535321197763233216280395318565871192813457502042544665921517333311533093237949232284975839922272) (456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585 + (535321197763233216280395318565871192813457502042544665921517333311533093237949232284975839922272 : Int) * 3) * (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 : Int) = (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401 : Int) * 3 * 456190790515436426356058509119098607398175282425090204571918335096656407285562446635286771418735585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH2)) = N3.frac (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401) (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401 : Int) * 1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 = (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401 : Int) * 1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH2)) = q11EdgeS004G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 1 4 q11EdgeS004G022082P01LogH2 q11EdgeS004G022082P01LogH1 q11EdgeS004G022082P01LogH2_exact hBridge32
theorem q11EdgeS004G022082P01LogH0_exact : hsum (q11EdgeS004G022082P01LogY ^ 2) 0 6 = q11EdgeS004G022082P01LogH0 := by
  have hBridge1 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt2 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge6 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge8 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P01LogH0 = N3.frac (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188) (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P01LogH1 = N3.frac (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401) (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755) := rfl
  have hInt19 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6095964245402991501369 : Int) * (457796754108726126004899695074796220976615654931217838569682887096591006565276294332141698938502401 : Int) * (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) = (930237548236113169294454565656703321901003479137018570816056508640660739869255425284105193585959872917043240393133762323 : Int) * 1043329401131906618662969 * 1368572371546309279068175527357295822194525847275270613715755005289969221856687339905860314256206755 := rfl
  have hBridge23 : ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH1) = N3.frac (930237548236113169294454565656703321901003479137018570816056508640660739869255425284105193585959872917043240393133762323) (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 + (930237548236113169294454565656703321901003479137018570816056508640660739869255425284105193585959872917043240393133762323 : Int) * 1) * (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) = (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188 : Int) * 1 * 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH1)) = N3.frac (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188) (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188 : Int) * 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 = (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188 : Int) * 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P01LogY ^ 2) * q11EdgeS004G022082P01LogH1)) = q11EdgeS004G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 0 5 q11EdgeS004G022082P01LogH1 q11EdgeS004G022082P01LogH0 q11EdgeS004G022082P01LogH1_exact hBridge32
theorem q11EdgeS004G022082P01LogP0_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P01LogP0 := by
  have hBridge1 : q11EdgeS004G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P01LogP1_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P01LogP1 := by
  have hBridge1 : q11EdgeS004G022082P01LogP1 = N3.frac (6095964245402991501369) (1043329401131906618662969) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6095964245402991501369 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP0 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6095964245402991501369 : Int) * 1043329401131906618662969 = (6095964245402991501369 : Int) * 1043329401131906618662969 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP0 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 0 q11EdgeS004G022082P01LogP0 q11EdgeS004G022082P01LogP1 q11EdgeS004G022082P01LogP0_exact hBridge19
theorem q11EdgeS004G022082P01LogP2_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P01LogP2 := by
  have hBridge1 : q11EdgeS004G022082P01LogP2 = N3.frac (37160780081231663591930987252985640728874161) (1088536239266262907892541091350235921697211894961) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP1 = N3.frac (6095964245402991501369) (1043329401131906618662969) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1088536239266262907892541091350235921697211894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6095964245402991501369 : Int) * (6095964245402991501369 : Int) * (1088536239266262907892541091350235921697211894961 : Int) = (37160780081231663591930987252985640728874161 : Int) * 1043329401131906618662969 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP1 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (37160780081231663591930987252985640728874161) (1088536239266262907892541091350235921697211894961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1088536239266262907892541091350235921697211894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088536239266262907892541091350235921697211894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37160780081231663591930987252985640728874161 : Int) * 1088536239266262907892541091350235921697211894961 = (37160780081231663591930987252985640728874161 : Int) * 1088536239266262907892541091350235921697211894961 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP1 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 1 q11EdgeS004G022082P01LogP1 q11EdgeS004G022082P01LogP2 q11EdgeS004G022082P01LogP1_exact hBridge19
theorem q11EdgeS004G022082P01LogP3_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P01LogP3 := by
  have hBridge1 : q11EdgeS004G022082P01LogP3 = N3.frac (226530786706471895375258346691365039288547708945500878610460226409) (1135701862624047893813760392895393581961683738464301648226355624688399209) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP2 = N3.frac (37160780081231663591930987252985640728874161) (1088536239266262907892541091350235921697211894961) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1088536239266262907892541091350235921697211894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1135701862624047893813760392895393581961683738464301648226355624688399209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37160780081231663591930987252985640728874161 : Int) * (6095964245402991501369 : Int) * (1135701862624047893813760392895393581961683738464301648226355624688399209 : Int) = (226530786706471895375258346691365039288547708945500878610460226409 : Int) * 1088536239266262907892541091350235921697211894961 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP2 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (226530786706471895375258346691365039288547708945500878610460226409) (1135701862624047893813760392895393581961683738464301648226355624688399209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1135701862624047893813760392895393581961683738464301648226355624688399209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1135701862624047893813760392895393581961683738464301648226355624688399209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226530786706471895375258346691365039288547708945500878610460226409 : Int) * 1135701862624047893813760392895393581961683738464301648226355624688399209 = (226530786706471895375258346691365039288547708945500878610460226409 : Int) * 1135701862624047893813760392895393581961683738464301648226355624688399209 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP2 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 2 q11EdgeS004G022082P01LogP2 q11EdgeS004G022082P01LogP3 q11EdgeS004G022082P01LogP2_exact hBridge19
theorem q11EdgeS004G022082P01LogP4_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P01LogP4 := by
  have hBridge1 : q11EdgeS004G022082P01LogP4 = N3.frac (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921) (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP3 = N3.frac (226530786706471895375258346691365039288547708945500878610460226409) (1135701862624047893813760392895393581961683738464301648226355624688399209) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1135701862624047893813760392895393581961683738464301648226355624688399209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226530786706471895375258346691365039288547708945500878610460226409 : Int) * (6095964245402991501369 : Int) * (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 : Int) = (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921 : Int) * 1135701862624047893813760392895393581961683738464301648226355624688399209 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP3 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921) (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921 : Int) * 1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 = (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921 : Int) * 1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP3 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 3 q11EdgeS004G022082P01LogP3 q11EdgeS004G022082P01LogP4 q11EdgeS004G022082P01LogP3_exact hBridge19
theorem q11EdgeS004G022082P01LogP5_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P01LogP5 := by
  have hBridge1 : q11EdgeS004G022082P01LogP5 = N3.frac (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849) (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP4 = N3.frac (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921) (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1380923576245663966146097554894653778535408982559369522460983454052806731353622573453921 : Int) * (6095964245402991501369 : Int) * (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 : Int) = (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849 : Int) * 1184911144195938769755996127582074304930325408896338193693294376874432226715746614637108497191521 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP4 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849) (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849 : Int) * 1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 = (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849 : Int) * 1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP4 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 4 q11EdgeS004G022082P01LogP4 q11EdgeS004G022082P01LogP5 q11EdgeS004G022082P01LogP4_exact hBridge19
theorem q11EdgeS004G022082P01LogP6_exact : (q11EdgeS004G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P01LogP6 := by
  have hBridge1 : q11EdgeS004G022082P01LogP6 = N3.frac (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281) (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681) := rfl
  have hBridge2 : q11EdgeS004G022082P01LogP5 = N3.frac (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849) (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849) := rfl
  have hBridge3 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hInt4 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge8 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge10 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge9.trans hBridge8
  have hInt11 : (1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8418060746427599339178590007013213218053338044977178490474928603477122466100011671476574377587810107729917849 : Int) * (6095964245402991501369 : Int) * (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 : Int) = (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281 : Int) * 1236252634468471045729156324758556627557258691293916768911782789665977453781009558155461082942081883731866216660543485849 * 1043329401131906618662969 := rfl
  have hBridge15 : (q11EdgeS004G022082P01LogP5 * (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281) (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281 : Int) * 1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 = (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281 : Int) * 1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 := rfl
  have hBridge19 : (q11EdgeS004G022082P01LogP5 * (q11EdgeS004G022082P01LogY ^ 2)) = q11EdgeS004G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01LogY ^ 2) 5 q11EdgeS004G022082P01LogP5 q11EdgeS004G022082P01LogP6 q11EdgeS004G022082P01LogP5_exact hBridge19
def q11EdgeS004G022082P01LogPositive : QI := ⟨((677914427421 : Rat) / 549755813888), ((338957213711 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P01LogPositive_exact : logPos q11EdgeS004G022082P01LogArgument q11EdgeS004G022082P01LogK = q11EdgeS004G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P01LogArgument q11EdgeS004G022082P01LogK q11EdgeS004G022082P01LogDown q11EdgeS004G022082P01LogUp q11EdgeS004G022082P01LogY q11EdgeS004G022082P01LogH0 q11EdgeS004G022082P01LogP6 q11EdgeS004G022082P01LogPositive
    q11EdgeS004G022082P01LogDown_exact q11EdgeS004G022082P01LogUp_exact q11EdgeS004G022082P01LogY_exact q11EdgeS004G022082P01LogH0_exact q11EdgeS004G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01LogDown = N3.frac (471679157675) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P01LogUp = N3.frac (943358315351) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P01LogY = N3.frac (-78076656213) (1021434971563) := rfl
  have hBridge7 : q11EdgeS004G022082P01LogH0 = N3.frac (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188) (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865) := rfl
  have hBridge8 : q11EdgeS004G022082P01LogP6 = N3.frac (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281) (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (471679157675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471679157674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1021434971563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021434971562 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78076656213 : Int) * 1 < (0 : Int) * 1021434971563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78076656212 rfl
  have hBridge16 : q11EdgeS004G022082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082P01LogY) = N3.frac (78076656213) (1021434971563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78076656213) (1021434971563))
  have hInt18 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78076656213 : Int) * (476887501818597465775019639597701004931445599627294974601852430530041980445557935315136622126287485109685536654702375814188 : Int) * (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) = (-37233781531767046625149242004192862987197095715211950663131398771452553075705495478574013860880237044913274241927607486278682443750044 : Int) * 1021434971563 * 475957264270361352605725185032044301609544596148157956031036374021401319705688679889852516932701525236768493414309242051865 := rfl
  have hBridge22 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0) = N3.frac (-37233781531767046625149242004192862987197095715211950663131398771452553075705495478574013860880237044913274241927607486278682443750044) (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37233781531767046625149242004192862987197095715211950663131398771452553075705495478574013860880237044913274241927607486278682443750044 : Int) * (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) = (-74467563063534093250298484008385725974394191430423901326262797542905106151410990957148027721760474089826548483855214972557364887500088 : Int) * 1 * 486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) = N3.frac (-74467563063534093250298484008385725974394191430423901326262797542905106151410990957148027721760474089826548483855214972557364887500088) (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1317465948368813122034922795613142181449587226138906489124117295480906711816094331602341526769888584005778596357226347260539119826759507631110697431168109403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78076656213 : Int) * (51316197325853063991636615413220819269961292259243312593185678244942305772600223799861407270455187666108285624238262231327541035281 : Int) * (1317465948368813122034922795613142181449587226138906489124117295480906711816094331602341526769888584005778596357226347260539119826759507631110697431168109403 : Int) = (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 1021434971563 * 1289818720767731754352367692639690491362118714361145221587280602053390761436966047360179566542476924889195014299749831269268305502496302951825681 := rfl
  have hBridge32 : ((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) = N3.frac (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853) (1317465948368813122034922795613142181449587226138906489124117295480906711816094331602341526769888584005778596357226347260539119826759507631110697431168109403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1021434971563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78076656213 : Int) * (-78076656213 : Int) * (1043329401131906618662969 : Int) = (6095964245402991501369 : Int) * 1021434971563 * 1021434971563 := rfl
  have hBridge37 : (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) = N3.frac (6095964245402991501369) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082P01LogY ^ 2) = (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogY) := pow_two q11EdgeS004G022082P01LogY
  have hBridge39 : (q11EdgeS004G022082P01LogY ^ 2) = N3.frac (6095964245402991501369) (1043329401131906618662969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1043329401131906618662969 - (6095964245402991501369 : Int) * 1) * (1043329401131906618662969 : Int) = (1037233436886503627161600 : Int) * 1 * 1043329401131906618662969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2)) = N3.frac (1037233436886503627161600) (1043329401131906618662969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1317465948368813122034922795613142181449587226138906489124117295480906711816094331602341526769888584005778596357226347260539119826759507631110697431168109403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1043329401131906618662969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1309768259310037280721997560819841852327314917590519131117887653560884811899319182966774652637594611672216340256949236773605620305706100455343962675426099200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1037233436886503627161600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 1043329401131906618662969 * (1309768259310037280721997560819841852327314917590519131117887653560884811899319182966774652637594611672216340256949236773605620305706100455343962675426099200 : Int) = (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 1317465948368813122034922795613142181449587226138906489124117295480906711816094331602341526769888584005778596357226347260539119826759507631110697431168109403 * (1037233436886503627161600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))) = N3.frac (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853) (1309768259310037280721997560819841852327314917590519131117887653560884811899319182966774652637594611672216340256949236773605620305706100455343962675426099200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1309768259310037280721997560819841852327314917590519131117887653560884811899319182966774652637594611672216340256949236773605620305706100455343962675426099200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * (654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 : Int) = (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 1 * 1309768259310037280721997560819841852327314917590519131117887653560884811899319182966774652637594611672216340256949236773605620305706100455343962675426099200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2)))) = N3.frac (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853) (654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G022082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((943358315351 : Int) * 549755813888 - (471679157675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (943358315350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471679157675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (943358315350 : Int) = (1 : Int) * 1099511627776 * (471679157675 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) / q11EdgeS004G022082P01LogDown) = N3.frac (1) (943358315350) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-74467563063534093250298484008385725974394191430423901326262797542905106151410990957148027721760474089826548483855214972557364887500088 : Int) * 654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 - (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995) * (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) = (-702184057935954578969310728144771537011238383871015921699899581859852943131623013715541309283099258650851983900950429370677206138986032268344736908087685251 : Int) * 486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 * 654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) = N3.frac (-702184057935954578969310728144771537011238383871015921699899581859852943131623013715541309283099258650851983900950429370677206138986032268344736908087685251) (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-702184057935954578969310728144771537011238383871015921699899581859852943131623013715541309283099258650851983900950429370677206138986032268344736908087685251 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) * (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Int) = (107819579600480331065929532951604481360558402560969593109706126734813729925431022078867850178171510564944938092958477243998481532630549901833452082678122040964934459915721 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogK : Rat) * L2.lo)) = N3.frac (107819579600480331065929532951604481360558402560969593109706126734813729925431022078867850178171510564944938092958477243998481532630549901833452082678122040964934459915721) (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-74467563063534093250298484008385725974394191430423901326262797542905106151410990957148027721760474089826548483855214972557364887500088 : Int) * 654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 + (4006597096769099614227701528840938841194973453542158188857451726805593613826833028708639612501708399429134448314460900235902700010284740850853 : Int) * 486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995) * (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) = (-702184057935898486609955960750172349189834610727239192071549991645208938807447735404947733620697337696276959983358421488400803686382729630544592921715773309 : Int) * 486159394695199824142563120324199084458301379695974041153393843043968688946990788272622515605417958414985352912659313432534810046114995 * 654884129655018640360998780409920926163657458795259565558943826780442405949659591483387326318797305836108170128474618386802810152853050227671981337713049600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) = N3.frac (-702184057935898486609955960750172349189834610727239192071549991645208938807447735404947733620697337696276959983358421488400803686382729630544592921715773309) (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (943358315350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-702184057935898486609955960750172349189834610727239192071549991645208938807447735404947733620697337696276959983358421488400803686382729630544592921715773309 : Int) * 943358315350 + (1 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) * (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) = (-702184057931039051087956742404567089917902920870909775224409018427187039926792369332917893066238169029097859423524937649380841282117884803711985141921845117 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 * 943358315350 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) / q11EdgeS004G022082P01LogDown)) = N3.frac (-702184057931039051087956742404567089917902920870909775224409018427187039926792369332917893066238169029097859423524937649380841282117884803711985141921845117) (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-702184057931039051087956742404567089917902920870909775224409018427187039926792369332917893066238169029097859423524937649380841282117884803711985141921845117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200) * (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Int) = (107819579600574087319944928374642481621071506922042992452086302665901214993230701986810614649228569355199941965751458468115796428997943245225785897457513956041903754248759 : Int) * 4584188907585130482526991462869446483145602211566816958912606787463096841647617140383711284231581140852757190899322328707619671069971351593703869363991347200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) / q11EdgeS004G022082P01LogDown)) + ((q11EdgeS004G022082P01LogK : Rat) * L2.hi)) = N3.frac (107819579600574087319944928374642481621071506922042992452086302665901214993230701986810614649228569355199941965751458468115796428997943245225785897457513956041903754248759) (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1355828854842 : Int) * 87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 ≤ (107819579600480331065929532951604481360558402560969593109706126734813729925431022078867850178171510564944938092958477243998481532630549901833452082678122040964934459915721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50124792154143175376655380491611111633058903155694308880913219691746285499657850667188369812675847533499852189740659782878728997040833165192566382890441759089820482666496 rfl
  have hInt115 : (107819579600480331065929532951604481360558402560969593109706126734813729925431022078867850178171510564944938092958477243998481532630549901833452082678122040964934459915721 : Int) * 1099511627776 < ((1355828854842 : Int)+1) * 87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37311672300224089991367375376717869445005103870345138119830775735635169762480842958904756183562501252906801994587845327053591999624574999665371799253558240910179517333503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogK : Rat) * L2.lo))) = N3.frac (1355828854842) 1099511627776 := root129_rdn_cert (1355828854842 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1355828854844 : Int)-1) * 87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 < (107819579600574087319944928374642481621071506922042992452086302665901214993230701986810614649228569355199941965751458468115796428997943245225785897457513956041903754248759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65774419166423467757444422163957563577772657683770042103426333022884608511429952054421593664646173050888023202446125164231812323747311487991519086478906899978484117929983 rfl
  have hInt119 : (107819579600574087319944928374642481621071506922042992452086302665901214993230701986810614649228569355199941965751458468115796428997943245225785897457513956041903754248759 : Int) * 1099511627776 ≤ (1355828854844 : Int) * 87436464454367265368022755868328981078064007026039447000743995427381455262138693626093125996238348786406654184328505109932320996665408164857938182144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21662045287943797610578333704371417500291349342269404897317662404496846750708741571671532331592175735518630981882379945700508672918096676866419095665093100021515882070016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) / q11EdgeS004G022082P01LogDown)) + ((q11EdgeS004G022082P01LogK : Rat) * L2.hi))) = N3.frac (1355828854844) 1099511627776 := root129_rup_cert (1355828854844 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082P01LogPositive.lo = N3.frac (677914427421) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G022082P01LogPositive.hi = N3.frac (338957213711) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1355828854842 : Int) * 549755813888 = (677914427421 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogK : Rat) * L2.lo))) = q11EdgeS004G022082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1355828854844 : Int) * 274877906944 = (338957213711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082P01LogY * q11EdgeS004G022082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P01LogY) * q11EdgeS004G022082P01LogP6) / ((1 : Rat) - (q11EdgeS004G022082P01LogY ^ 2))))) + ((q11EdgeS004G022082P01LogUp - q11EdgeS004G022082P01LogDown) / q11EdgeS004G022082P01LogDown)) + ((q11EdgeS004G022082P01LogK : Rat) * L2.hi))) = q11EdgeS004G022082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082P01LogValue : QI := ⟨((677914427421 : Rat) / 549755813888), ((338957213711 : Rat) / 274877906944)⟩
theorem q11EdgeS004G022082P01LogValue_exact : logI q11EdgeS004G022082P01LogArgument = q11EdgeS004G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P01LogArgument q11EdgeS004G022082P01LogK q11EdgeS004G022082P01LogPositive q11EdgeS004G022082P01LogValue q11EdgeS004G022082P01LogK_exact q11EdgeS004G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01LogArgument = N3.frac (29001382074398874779338832805892129057715809) (8450489144345721088724647912361421006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8450489144345721088724647912361421006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8450489144345721088724647912361421006249999 rfl
  have hInt7 : (0 : Int) * 8450489144345721088724647912361421006250000 < (29001382074398874779338832805892129057715809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29001382074398874779338832805892129057715808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P01LogPositive.lo = N3.frac (677914427421) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082P01LogPositive.hi = N3.frac (338957213711) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G022082P01LogValue.lo = N3.frac (677914427421) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082P01LogValue.hi = N3.frac (338957213711) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (677914427421 : Int) * 549755813888 = (677914427421 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082P01LogPositive.lo = q11EdgeS004G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (338957213711 : Int) * 274877906944 = (338957213711 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G022082P01LogPositive.hi = q11EdgeS004G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P01AtanMagnitude : Rat := ((4864758040417383514447 : Rat) / 2309872568475000000000)
def q11EdgeS004G022082P01AtanReduced : Rat := ((2309872568475000000000 : Rat) / 4864758040417383514447)
def q11EdgeS004G022082P01AtanRatio : Rat := ((-245012903467383514447 : Rat) / 12039388649309767028894)
def q11EdgeS004G022082P01AtanDown : Rat := ((-2797012209 : Rat) / 137438953472)
def q11EdgeS004G022082P01AtanUp : Rat := ((-22376097671 : Rat) / 1099511627776)
def q11EdgeS004G022082P01AtanIndex : Nat := 2
theorem q11EdgeS004G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P01AtanArgument = q11EdgeS004G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P01AtanArgument = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt5 : (0 : Int) * 2309872568475000000000 ≤ (4864758040417383514447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4864758040417383514447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P01AtanMagnitude = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hInt8 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4864758040417383514447 : Int) * 2309872568475000000000 = (4864758040417383514447 : Int) * 2309872568475000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P01AtanArgument = q11EdgeS004G022082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P01AtanMagnitude = q11EdgeS004G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P01AtanMagnitude = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt5 : (1 : Int) * 2309872568475000000000 < (4864758040417383514447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2554885471942383514446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2309872568475000000000 * (4864758040417383514447 : Int) = (2309872568475000000000 : Int) * 1 * (4864758040417383514447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P01AtanMagnitude) = N3.frac (2309872568475000000000) (4864758040417383514447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P01AtanReduced = N3.frac (2309872568475000000000) (4864758040417383514447) := rfl
  have hInt14 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2309872568475000000000 : Int) * 4864758040417383514447 = (2309872568475000000000 : Int) * 4864758040417383514447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P01AtanMagnitude) = q11EdgeS004G022082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P01AtanIndex_exact : atIdx q11EdgeS004G022082P01AtanReduced = q11EdgeS004G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P01AtanReduced = N3.frac (2309872568475000000000) (4864758040417383514447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4864758040417383514447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4864758040417383514446 rfl
  have hInt12 : (1 : Int) * 4864758040417383514447 ≤ (2309872568475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13614222507382616485553 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4864758040417383514447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4864758040417383514446 rfl
  have hInt24 : (3 : Int) * 4864758040417383514447 ≤ (2309872568475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3884706426547849456659 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4864758040417383514447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4864758040417383514446 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2309872568475000000000 : Int) * 8 < (5 : Int) * 4864758040417383514447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5844809654286917572234 rfl
  have hBridge37 : q11EdgeS004G022082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G022082P01AtanIndex]
theorem q11EdgeS004G022082P01AtanRatio_exact : (q11EdgeS004G022082P01AtanReduced - (q11EdgeS004G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P01AtanReduced * ((q11EdgeS004G022082P01AtanIndex : Rat) / 4)) = q11EdgeS004G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P01AtanReduced = N3.frac (2309872568475000000000) (4864758040417383514447) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G022082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G022082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9729516080834767028894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2309872568475000000000 : Int) * 2 - (1 : Int) * 4864758040417383514447) * (9729516080834767028894 : Int) = (-245012903467383514447 : Int) * 4864758040417383514447 * 2 := rfl
  have hBridge16 : (q11EdgeS004G022082P01AtanReduced - ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-245012903467383514447) (9729516080834767028894) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2309872568475000000000 : Int) * (1 : Int) * (4864758040417383514447 : Int) = (1154936284237500000000 : Int) * 4864758040417383514447 * 2 := rfl
  have hBridge22 : (q11EdgeS004G022082P01AtanReduced * ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1154936284237500000000) (4864758040417383514447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4864758040417383514447 + (1154936284237500000000 : Int) * 1) * (4864758040417383514447 : Int) = (6019694324654883514447 : Int) * 1 * 4864758040417383514447 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P01AtanReduced * ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6019694324654883514447) (4864758040417383514447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9729516080834767028894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4864758040417383514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12039388649309767028894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6019694324654883514447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-245012903467383514447 : Int) * 4864758040417383514447 * (12039388649309767028894 : Int) = (-245012903467383514447 : Int) * 9729516080834767028894 * (6019694324654883514447 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P01AtanReduced - ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P01AtanReduced * ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-245012903467383514447) (12039388649309767028894) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P01AtanRatio = N3.frac (-245012903467383514447) (12039388649309767028894) := rfl
  have hInt35 : (12039388649309767028894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12039388649309767028894 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-245012903467383514447 : Int) * 12039388649309767028894 = (-245012903467383514447 : Int) * 12039388649309767028894 := rfl
  have hBridge38 : ((q11EdgeS004G022082P01AtanReduced - ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P01AtanReduced * ((q11EdgeS004G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P01AtanDown_exact : rdn q11EdgeS004G022082P01AtanRatio = q11EdgeS004G022082P01AtanDown := by
  have hBridge1 : q11EdgeS004G022082P01AtanRatio = N3.frac (-245012903467383514447) (12039388649309767028894) := rfl
  have hInt2 : 0 < (12039388649309767028894 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-22376097672 : Int) * 12039388649309767028894 ≤ (-245012903467383514447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10576699928808807654896 rfl
  have hInt4 : (-245012903467383514447 : Int) * 1099511627776 < ((-22376097672 : Int)+1) * 12039388649309767028894 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462688720500959373997 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P01AtanRatio) = N3.frac (-22376097672) 1099511627776 := root129_rdn_cert (-22376097672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22376097672 : Int) * 137438953472 = (-2797012209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P01AtanRatio) = q11EdgeS004G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P01AtanUp_exact : rup q11EdgeS004G022082P01AtanRatio = q11EdgeS004G022082P01AtanUp := by
  have hBridge1 : q11EdgeS004G022082P01AtanRatio = N3.frac (-245012903467383514447) (12039388649309767028894) := rfl
  have hInt2 : 0 < (12039388649309767028894 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-22376097671 : Int)-1) * 12039388649309767028894 < (-245012903467383514447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10576699928808807654895 rfl
  have hInt4 : (-245012903467383514447 : Int) * 1099511627776 ≤ (-22376097671 : Int) * 12039388649309767028894 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1462688720500959373998 rfl
  have hBridge5 : (rup q11EdgeS004G022082P01AtanRatio) = N3.frac (-22376097671) 1099511627776 := root129_rup_cert (-22376097671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P01AtanUp = N3.frac (-22376097671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-22376097671 : Int) * 1099511627776 = (-22376097671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P01AtanRatio) = q11EdgeS004G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P01AtanH0 : Rat := ((925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G022082P01AtanH1 : Rat := ((49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G022082P01AtanH2 : Rat := ((518825493657487323920285403671810032107434519486178272101359597241853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G022082P01AtanH3 : Rat := ((3923667264499458710611264397285244410279081031 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G022082P01AtanH4 : Rat := ((207713715750588733865495 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P01AtanP1 : Rat := ((7823277297295059681 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G022082P01AtanP2 : Rat := ((61203667670372293616341784729351821761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G022082P01AtanP3 : Rat := ((478813263796815178845394774771275540097635079882569518241 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G022082P01AtanP4 : Rat := ((3745888936305374698440628749956628431140321092660398453603603154089513141121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G022082P01AtanP5 : Rat := ((29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G022082P01AtanP6 : Rat := ((229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G022082P01AtanH6_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 6 0 = q11EdgeS004G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P01AtanH5_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 5 1 = q11EdgeS004G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7823277297295059681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH6)) = q11EdgeS004G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 5 0 q11EdgeS004G022082P01AtanH6 q11EdgeS004G022082P01AtanH5 q11EdgeS004G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5594c5f9ff272aa6 : q11EdgeS004G022082P01AtanH4 = N3.frac (207713715750588733865495) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanH4_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 4 2 = q11EdgeS004G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH4 = N3.frac (207713715750588733865495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5594c5f9ff272aa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7823277297295059681 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-7823277297295059681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH5) = N3.frac (-7823277297295059681) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-7823277297295059681 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207713715750588733865495 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH5)) = N3.frac (207713715750588733865495) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207713715750588733865495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207713715750588733865495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH5)) = q11EdgeS004G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 4 1 q11EdgeS004G022082P01AtanH5 q11EdgeS004G022082P01AtanH4 q11EdgeS004G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf81fb56080b6034 : q11EdgeS004G022082P01AtanH3 = N3.frac (3923667264499458710611264397285244410279081031) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanH3_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 3 3 = q11EdgeS004G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH3 = N3.frac (3923667264499458710611264397285244410279081031) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cf81fb56080b6034
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH4 = N3.frac (207713715750588733865495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5594c5f9ff272aa6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7823277297295059681 : Int) * (207713715750588733865495 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-180555777418708899860288385838173539067455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH4) = N3.frac (-180555777418708899860288385838173539067455) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-180555777418708899860288385838173539067455 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3923667264499458710611264397285244410279081031 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH4)) = N3.frac (3923667264499458710611264397285244410279081031) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3923667264499458710611264397285244410279081031 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3923667264499458710611264397285244410279081031 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH4)) = q11EdgeS004G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 3 2 q11EdgeS004G022082P01AtanH4 q11EdgeS004G022082P01AtanH3 q11EdgeS004G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f701887161638b2 : q11EdgeS004G022082P01AtanH2 = N3.frac (518825493657487323920285403671810032107434519486178272101359597241853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanH2_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 2 4 = q11EdgeS004G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH2 = N3.frac (518825493657487323920285403671810032107434519486178272101359597241853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f701887161638b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH3 = N3.frac (3923667264499458710611264397285244410279081031) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cf81fb56080b6034
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7823277297295059681 : Int) * (3923667264499458710611264397285244410279081031 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-30695937032498425410927350663571672016102129545549631976980011111 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH3) = N3.frac (-30695937032498425410927350663571672016102129545549631976980011111) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-30695937032498425410927350663571672016102129545549631976980011111 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518825493657487323920285403671810032107434519486178272101359597241853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH3)) = N3.frac (518825493657487323920285403671810032107434519486178272101359597241853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518825493657487323920285403671810032107434519486178272101359597241853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518825493657487323920285403671810032107434519486178272101359597241853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH3)) = q11EdgeS004G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 2 3 q11EdgeS004G022082P01AtanH3 q11EdgeS004G022082P01AtanH2 q11EdgeS004G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b94a5d59f254b0d : q11EdgeS004G022082P01AtanH1 = N3.frac (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanH1_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 1 5 = q11EdgeS004G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH1 = N3.frac (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1b94a5d59f254b0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH2 = N3.frac (518825493657487323920285403671810032107434519486178272101359597241853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f701887161638b2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7823277297295059681 : Int) * (518825493657487323920285403671810032107434519486178272101359597241853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-4058915705788522559944099569363614943719294037976541968473235064810610755539810626028893 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH2) = N3.frac (-4058915705788522559944099569363614943719294037976541968473235064810610755539810626028893) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-4058915705788522559944099569363614943719294037976541968473235064810610755539810626028893 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH2)) = N3.frac (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH2)) = q11EdgeS004G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 1 4 q11EdgeS004G022082P01AtanH2 q11EdgeS004G022082P01AtanH1 q11EdgeS004G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_db089d4eaa04541f : q11EdgeS004G022082P01AtanH0 = N3.frac (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanH0_exact : hsum (-q11EdgeS004G022082P01AtanDown ^ 2) 0 6 = q11EdgeS004G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge8 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (-7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P01AtanH0 = N3.frac (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_db089d4eaa04541f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P01AtanH1 = N3.frac (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1b94a5d59f254b0d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7823277297295059681 : Int) * (49004001433431205883154642078642571155469800340472661405026709857395368193288670060659912681 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-127790630630258971609229433485778082487895800110298454304235711923118494782171264360957869681427422580714571587 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH1) = N3.frac (-127790630630258971609229433485778082487895800110298454304235711923118494782171264360957869681427422580714571587) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-127790630630258971609229433485778082487895800110298454304235711923118494782171264360957869681427422580714571587 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH1)) = N3.frac (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P01AtanDown ^ 2)) * q11EdgeS004G022082P01AtanH1)) = q11EdgeS004G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P01AtanDown ^ 2) 0 5 q11EdgeS004G022082P01AtanH1 q11EdgeS004G022082P01AtanH0 q11EdgeS004G022082P01AtanH1_exact hBridge33
theorem q11EdgeS004G022082P01AtanP0_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8307640d0f0afbcd : q11EdgeS004G022082P01AtanP1 = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP1_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP1 = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8307640d0f0afbcd
  have hBridge2 : q11EdgeS004G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP0 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7823277297295059681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (7823277297295059681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP0 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 0 q11EdgeS004G022082P01AtanP0 q11EdgeS004G022082P01AtanP1 q11EdgeS004G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_45a79cf6b8dca65b : q11EdgeS004G022082P01AtanP2 = N3.frac (61203667670372293616341784729351821761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP2_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP2 = N3.frac (61203667670372293616341784729351821761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_45a79cf6b8dca65b
  have hBridge2 : q11EdgeS004G022082P01AtanP1 = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8307640d0f0afbcd
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7823277297295059681 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (61203667670372293616341784729351821761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP1 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (61203667670372293616341784729351821761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61203667670372293616341784729351821761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (61203667670372293616341784729351821761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP1 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 1 q11EdgeS004G022082P01AtanP1 q11EdgeS004G022082P01AtanP2 q11EdgeS004G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9dad1c075b0254d3 : q11EdgeS004G022082P01AtanP3 = N3.frac (478813263796815178845394774771275540097635079882569518241) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP3_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP3 = N3.frac (478813263796815178845394774771275540097635079882569518241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9dad1c075b0254d3
  have hBridge2 : q11EdgeS004G022082P01AtanP2 = N3.frac (61203667670372293616341784729351821761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_45a79cf6b8dca65b
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61203667670372293616341784729351821761 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (478813263796815178845394774771275540097635079882569518241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP2 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (478813263796815178845394774771275540097635079882569518241) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478813263796815178845394774771275540097635079882569518241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (478813263796815178845394774771275540097635079882569518241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP2 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 2 q11EdgeS004G022082P01AtanP2 q11EdgeS004G022082P01AtanP3 q11EdgeS004G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e5c29e81854aad5f : q11EdgeS004G022082P01AtanP4 = N3.frac (3745888936305374698440628749956628431140321092660398453603603154089513141121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP4_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP4 = N3.frac (3745888936305374698440628749956628431140321092660398453603603154089513141121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e5c29e81854aad5f
  have hBridge2 : q11EdgeS004G022082P01AtanP3 = N3.frac (478813263796815178845394774771275540097635079882569518241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9dad1c075b0254d3
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478813263796815178845394774771275540097635079882569518241 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3745888936305374698440628749956628431140321092660398453603603154089513141121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP3 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (3745888936305374698440628749956628431140321092660398453603603154089513141121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3745888936305374698440628749956628431140321092660398453603603154089513141121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3745888936305374698440628749956628431140321092660398453603603154089513141121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP3 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 3 q11EdgeS004G022082P01AtanP3 q11EdgeS004G022082P01AtanP4 q11EdgeS004G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_440bb145e2fb2467 : q11EdgeS004G022082P01AtanP5 = N3.frac (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP5_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP5 = N3.frac (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_440bb145e2fb2467
  have hBridge2 : q11EdgeS004G022082P01AtanP4 = N3.frac (3745888936305374698440628749956628431140321092660398453603603154089513141121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e5c29e81854aad5f
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3745888936305374698440628749956628431140321092660398453603603154089513141121 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP4 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP4 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 4 q11EdgeS004G022082P01AtanP4 q11EdgeS004G022082P01AtanP5 q11EdgeS004G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ba5ac40e942f7aaf : q11EdgeS004G022082P01AtanP6 = N3.frac (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanP6_exact : (q11EdgeS004G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P01AtanP6 = N3.frac (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ba5ac40e942f7aaf
  have hBridge2 : q11EdgeS004G022082P01AtanP5 = N3.frac (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_440bb145e2fb2467
  have hBridge3 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2797012209 : Int) * (-2797012209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (7823277297295059681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P01AtanDown ^ 2) = (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanDown) := pow_two q11EdgeS004G022082P01AtanDown
  have hBridge10 : (q11EdgeS004G022082P01AtanDown ^ 2) = N3.frac (7823277297295059681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29305127873586577731996485379048544056406433374228122160888925001839253309811322022801470242401 : Int) * (7823277297295059681 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P01AtanP5 * (q11EdgeS004G022082P01AtanDown ^ 2)) = N3.frac (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P01AtanP5 * (q11EdgeS004G022082P01AtanDown ^ 2)) = q11EdgeS004G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P01AtanDown ^ 2) 5 q11EdgeS004G022082P01AtanP5 q11EdgeS004G022082P01AtanP6 q11EdgeS004G022082P01AtanP5_exact hBridge19
def q11EdgeS004G022082P01AtanSeries : QI := ⟨((-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249 : Rat) / (5005 * 2 ^ 481)), ((-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G022082P01AtanShifted : QI := ⟨((1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239 : Rat) / (477313995361328125 * 2 ^ 481)), ((264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G022082P01AtanPositive : QI := ⟨((672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Rat) / (95462799072265625 * 2 ^ 481)), ((3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G022082P01AtanValue : QI := ⟨((1239695898229 : Rat) / 1099511627776), ((1239695898231 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a0e54f81c0e6d7e0 : q11EdgeS004G022082P01AtanSeries.lo = N3.frac (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aa8e0797949b482 : q11EdgeS004G022082P01AtanSeries.hi = N3.frac (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanSeries_exact : atser q11EdgeS004G022082P01AtanRatio = q11EdgeS004G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P01AtanRatio q11EdgeS004G022082P01AtanDown q11EdgeS004G022082P01AtanUp q11EdgeS004G022082P01AtanH0 q11EdgeS004G022082P01AtanP6 q11EdgeS004G022082P01AtanSeries
    q11EdgeS004G022082P01AtanDown_exact q11EdgeS004G022082P01AtanUp_exact q11EdgeS004G022082P01AtanH0_exact q11EdgeS004G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01AtanDown = N3.frac (-2797012209) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G022082P01AtanUp = N3.frac (-22376097671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P01AtanH0 = N3.frac (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_db089d4eaa04541f
  have hBridge7 : q11EdgeS004G022082P01AtanP6 = N3.frac (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ba5ac40e942f7aaf
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2797012209 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2797012208 rfl
  have hBridge11 : q11EdgeS004G022082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2797012209 : Int) * (925761637202125752791539601044742451590101192281505727373338156904934967566401061486767735253529786060729330366653 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-2589366601878174331311252096029133792358104498356828084366652325948660756634242787169049047451402521957017952479922887466477 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) = N3.frac (-2589366601878174331311252096029133792358104498356828084366652325948660756634242787169049047451402521957017952479922887466477) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082P01AtanDown) = N3.frac (2797012209) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2797012209) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2797012209 : Int) * (229262141587758521216698518501187500646451965114139701237972411651645630549554637429409981331832906606150831734081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) = N3.frac (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat)) = N3.frac (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2589366601878174331311252096029133792358104498356828084366652325948660756634242787169049047451402521957017952479922887466477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) - (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat))) = N3.frac (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2589366601878174331311252096029133792358104498356828084366652325948660756634242787169049047451402521957017952479922887466477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (641249009082447228786891290920033820306321538956290822894221249794826683588607700402628093451598720125360630855729198394929 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-635852778733721067030714933642193865189151355340514667362561294918149264647357146481518736135398251200404670503996537711390045551424131295083939919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) + (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat))) = N3.frac (-635852778733721067030714933642193865189151355340514667362561294918149264647357146481518736135398251200404670503996537711390045551424131295083939919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22376097671 : Int) * 137438953472 - (-2797012209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G022082P01AtanUp - q11EdgeS004G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-635852778733721067030714933642193865189151355340514667362561294918149264647357146481518736135398251200404670503996537711390045551424131295083939919 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) + (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P01AtanUp - q11EdgeS004G022082P01AtanDown)) = N3.frac (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082P01AtanSeries.lo = N3.frac (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0e54f81c0e6d7e0
  have hBridge53 : q11EdgeS004G022082P01AtanSeries.hi = N3.frac (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4aa8e0797949b482
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) - (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat))) = q11EdgeS004G022082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082P01AtanDown * q11EdgeS004G022082P01AtanH0) + (((-q11EdgeS004G022082P01AtanDown) * q11EdgeS004G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P01AtanUp - q11EdgeS004G022082P01AtanDown)) = q11EdgeS004G022082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_20c81e8c3c6d64dc : q11EdgeS004G022082P01AtanShifted.lo = N3.frac (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bb8c029e993f977 : q11EdgeS004G022082P01AtanShifted.hi = N3.frac (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanShifted_exact : atanS q11EdgeS004G022082P01AtanReduced = q11EdgeS004G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P01AtanReduced q11EdgeS004G022082P01AtanRatio q11EdgeS004G022082P01AtanIndex q11EdgeS004G022082P01AtanSeries q11EdgeS004G022082P01AtanShifted
    q11EdgeS004G022082P01AtanIndex_exact q11EdgeS004G022082P01AtanRatio_exact q11EdgeS004G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P01AtanSeries.lo = N3.frac (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0e54f81c0e6d7e0
  have hBridge9 : q11EdgeS004G022082P01AtanSeries.hi = N3.frac (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4aa8e0797949b482
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-635852778733721067031208695379187349555317261634523093404197162503145608580985696843860752681761479129714694135954268725886573237183042777848035249 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G022082P01AtanSeries.lo) = N3.frac (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-635852778705300537225249992335948820982280553040202362595061084826673808030957930567397200149088983943979774834999534425145028203319907223590062159 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G022082P01AtanSeries.hi) = N3.frac (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P01AtanShifted.lo = N3.frac (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_20c81e8c3c6d64dc
  have hBridge21 : q11EdgeS004G022082P01AtanShifted.hi = N3.frac (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bb8c029e993f977
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G022082P01AtanSeries.lo) = q11EdgeS004G022082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G022082P01AtanSeries.hi) = q11EdgeS004G022082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_613c72b7f95e96f7 : q11EdgeS004G022082P01AtanPositive.lo = N3.frac (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6b826d7cd410b06 : q11EdgeS004G022082P01AtanPositive.hi = N3.frac (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P01AtanPositive_exact : atanP q11EdgeS004G022082P01AtanMagnitude = q11EdgeS004G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P01AtanMagnitude q11EdgeS004G022082P01AtanReduced q11EdgeS004G022082P01AtanShifted q11EdgeS004G022082P01AtanPositive
    q11EdgeS004G022082P01AtanReduced_exact q11EdgeS004G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01AtanMagnitude = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt7 : (1 : Int) * 2309872568475000000000 < (4864758040417383514447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2554885471942383514446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P01AtanShifted.lo = N3.frac (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_20c81e8c3c6d64dc
  have hBridge24 : q11EdgeS004G022082P01AtanShifted.hi = N3.frac (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bb8c029e993f977
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (264216111113828310667106247417348314922444728266924634727757945193711045677812857067241879009728929970095648134754731549027113316441440776760696744122155167221293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P01AtanShifted.hi) = N3.frac (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1321080555566431160399091016632344219455404631852759167068957921208142233835486106220693350084974076707173493722420557070310717204156550821989995015304753598718239 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P01AtanShifted.lo) = N3.frac (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P01AtanPositive.lo = N3.frac (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_613c72b7f95e96f7
  have hBridge46 : q11EdgeS004G022082P01AtanPositive.hi = N3.frac (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6b826d7cd410b06
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P01AtanShifted.hi) = q11EdgeS004G022082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P01AtanShifted.lo) = q11EdgeS004G022082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P01AtanValue_exact : atanI q11EdgeS004G022082P01AtanArgument = q11EdgeS004G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P01AtanArgument q11EdgeS004G022082P01AtanMagnitude q11EdgeS004G022082P01AtanPositive q11EdgeS004G022082P01AtanValue
    q11EdgeS004G022082P01AtanMagnitude_exact q11EdgeS004G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01AtanArgument = N3.frac (4864758040417383514447) (2309872568475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt7 : (0 : Int) * 2309872568475000000000 ≤ (4864758040417383514447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4864758040417383514447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P01AtanPositive.lo = N3.frac (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_613c72b7f95e96f7
  have hBridge10 : q11EdgeS004G022082P01AtanPositive.hi = N3.frac (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6b826d7cd410b06
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1239695898229 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43386078576976409067967418035917906653259915041149076969568634280525480677363939692591640873180823363085039755019991322461754849685371566353640502596420635721728 rfl
  have hInt13 : (672012600428237835980522860268610162460213082462295751833136083333794968432231520793913183316425482594465447280488460820297744186005570976369584282161171759528403 : Int) * 1099511627776 < ((1239695898229 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 552635630648927716834776651449357261203785590636576928968010733659423003849954134675012883580279004657198994602533114893652942350129915755041559497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P01AtanPositive.lo) = N3.frac (1239695898229) 1099511627776 := root129_rdn_cert (1239695898229 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1239695898231 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216930412596640707077033147752484988227478017922334662263002930694124442646513513881370389915243025315176542248996482944668197424870103121363873191273239880400895 rfl
  have hInt17 : (3360063002143899572853955064528095770605453023530474644931938359071330986863175267283580673658980937974822096465131900476820671167017335599064277546107263218065121 : Int) * 1099511627776 ≤ (1239695898231 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2763178133532879922436687199673890851057749510466295367424893909005617979990076857956652232352056114786243629538769048135905288574206333485612126808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G022082P01AtanPositive.hi) = N3.frac (1239695898231) 1099511627776 := root129_rup_cert (1239695898231 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P01AtanValue.lo = N3.frac (1239695898229) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082P01AtanValue.hi = N3.frac (1239695898231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1239695898229 : Int) * 1099511627776 = (1239695898229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P01AtanPositive.lo) = q11EdgeS004G022082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1239695898231 : Int) * 1099511627776 = (1239695898231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P01AtanPositive.hi) = q11EdgeS004G022082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P01 : EV := ⟨⟨((279524892977 : Rat) / 1099511627776), ((279524892981 : Rat) / 1099511627776)⟩, ⟨((677914427421 : Rat) / 1099511627776), ((338957213711 : Rat) / 549755813888)⟩, ⟨((1239695898229 : Rat) / 1099511627776), ((1239695898231 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082P01AtU_exact : edge q11EdgeS004G022082P01U q11EdgeS004G022082Y = q11EdgeS004G022082P01 := by
  refine q11Edge082_exact q11EdgeS004G022082P01U q11EdgeS004G022082Y q11EdgeS004G022082P01LogArgument q11EdgeS004G022082P01AtanArgument q11EdgeS004G022082P01LogValue q11EdgeS004G022082P01AtanValue q11EdgeS004G022082P01
    q11EdgeS004G022082P01LogArgument_exact q11EdgeS004G022082P01AtanArgument_exact q11EdgeS004G022082P01LogValue_exact q11EdgeS004G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P01U = N3.frac (4864758040417383514447) (2906972504917396202500) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (2906972504917396202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2906972504917396202499 rfl
  have hInt18 : (0 : Int) * 2906972504917396202500 ≤ (4864758040417383514447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4864758040417383514447 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P01LogValue.lo = N3.frac (677914427421) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082P01LogValue.hi = N3.frac (338957213711) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (677914427421 : Int) * (1099511627776 : Int) = (677914427421 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) = N3.frac (677914427421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (338957213711 : Int) * (549755813888 : Int) = (338957213711 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) = N3.frac (338957213711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P01AtanValue.lo = N3.frac (1239695898229) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082P01AtanValue.hi = N3.frac (1239695898231) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((677914427421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-421597200355 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-421597200355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (639250014156360492606059184128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4864758040417383514447 : Int) * (-421597200355 : Int) * (639250014156360492606059184128000 : Int) = (-410193674048888965073037179205737 : Int) * 2906972504917396202500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (-410193674048888965073037179205737) (639250014156360492606059184128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1239695898229 : Int) * (9988281471193132696969674752 : Int) = (8948561089281695105408671875 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.lo) = N3.frac (8948561089281695105408671875) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (639250014156360492606059184128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (639250014156360492606059184128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-410193674048888965073037179205737 : Int) * 9988281471193132696969674752 + (8948561089281695105408671875 : Int) * 639250014156360492606059184128000) * (639250014156360492606059184128000 : Int) = (162514235665139521673117820794263 : Int) * 639250014156360492606059184128000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.lo)) = N3.frac (162514235665139521673117820794263) (639250014156360492606059184128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((338957213711 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-210798600177 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-210798600177) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4864758040417383514447 : Int) * (-210798600177 : Int) * (1598125035390901231515147960320000 : Int) = (-1025484185119790033662384256257119 : Int) * 2906972504917396202500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1025484185119790033662384256257119) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1239695898231 : Int) * (9988281471193132696969674752 : Int) = (8948561089296131808961640625 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.hi) = N3.frac (8948561089296131808961640625) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1025484185119790033662384256257119 : Int) * 9988281471193132696969674752 + (8948561089296131808961640625 : Int) * 1598125035390901231515147960320000) * (1598125035390901231515147960320000 : Int) = (406285589167591055771478243742881 : Int) * 1598125035390901231515147960320000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.hi)) = N3.frac (406285589167591055771478243742881) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (639250014156360492606059184128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (279524892977 : Int) * 639250014156360492606059184128000 ≤ (162514235665139521673117820794263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347627893420112857426835263193088 rfl
  have hInt80 : (162514235665139521673117820794263 : Int) * 1099511627776 < ((279524892977 : Int)+1) * 639250014156360492606059184128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291622120736247635179223920934911 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.lo))) = N3.frac (279524892977) 1099511627776 := root129_rdn_cert (279524892977 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1598125035390901231515147960320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((279524892981 : Int)-1) * 1598125035390901231515147960320000 < (406285589167591055771478243742881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288855390974506394191488568262655 rfl
  have hInt84 : (406285589167591055771478243742881 : Int) * 1099511627776 ≤ (279524892981 : Int) * 1598125035390901231515147960320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309269644416394837323659392057344 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.hi))) = N3.frac (279524892981) 1099511627776 := root129_rup_cert (279524892981 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P01.g.lo = N3.frac (279524892977) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (279524892977 : Int) * 1099511627776 = (279524892977 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.lo))) = q11EdgeS004G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P01.g.hi = N3.frac (279524892981) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (279524892981 : Int) * 1099511627776 = (279524892981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P01AtanValue.hi))) = q11EdgeS004G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P01.l.lo = N3.frac (677914427421) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (677914427421 : Int) * 1099511627776 = (677914427421 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.lo) = q11EdgeS004G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P01.l.hi = N3.frac (338957213711) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (338957213711 : Int) * 549755813888 = (338957213711 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P01LogValue.hi) = q11EdgeS004G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P01.a.lo = N3.frac (1239695898229) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1239695898229 : Int) * 1099511627776 = (1239695898229 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082P01AtanValue.lo = q11EdgeS004G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P01.a.hi = N3.frac (1239695898231) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1239695898231 : Int) * 1099511627776 = (1239695898231 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082P01AtanValue.hi = q11EdgeS004G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P01_exact : edge (q11EdgeS004G022082X - pinnedEdge 1) q11EdgeS004G022082Y = q11EdgeS004G022082P01 := by
  rw [q11EdgeS004G022082P01U_exact]
  exact q11EdgeS004G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
