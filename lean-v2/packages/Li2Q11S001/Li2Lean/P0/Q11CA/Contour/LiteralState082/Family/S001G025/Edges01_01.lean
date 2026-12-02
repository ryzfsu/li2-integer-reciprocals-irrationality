/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P01U : Rat := ((1268795152389619639727 : Rat) / 626580060187319802500)
def q11EdgeS001G025082P01LogArgument : Rat := ((1615019884745100484352418120668997276634529 : Rat) / 392602571824345306214365008408639006250000)
def q11EdgeS001G025082P01AtanArgument : Rat := ((1268795152389619639727 : Rat) / 71963504762500000000)
theorem q11EdgeS001G025082P01U_exact : q11EdgeS001G025082X - pinnedEdge 1 = q11EdgeS001G025082P01U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (12 : Int) * 1253160120374639605000) * (626580060187319802500 : Int) = (1268795152389619639727 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 1) = N3.frac (1268795152389619639727) (626580060187319802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P01U = N3.frac (1268795152389619639727) (626580060187319802500) := rfl
  have hInt9 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268795152389619639727 : Int) * 626580060187319802500 = (1268795152389619639727 : Int) * 626580060187319802500 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 1) = q11EdgeS001G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P01LogArgument_exact : q11EdgeS001G025082P01U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P01LogArgument := by
  have hBridge1 : q11EdgeS001G025082P01U = N3.frac (1268795152389619639727) (626580060187319802500) := rfl
  have hInt2 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268795152389619639727 : Int) * (1268795152389619639727 : Int) * (392602571824345306214365008408639006250000 : Int) = (1609841138727398124171011870668997276634529 : Int) * 626580060187319802500 * 626580060187319802500 := rfl
  have hBridge6 : (q11EdgeS001G025082P01U * q11EdgeS001G025082P01U) = N3.frac (1609841138727398124171011870668997276634529) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01U ^ 2) = (q11EdgeS001G025082P01U * q11EdgeS001G025082P01U) := pow_two q11EdgeS001G025082P01U
  have hBridge8 : (q11EdgeS001G025082P01U ^ 2) = N3.frac (1609841138727398124171011870668997276634529) (392602571824345306214365008408639006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1609841138727398124171011870668997276634529 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 392602571824345306214365008408639006250000) * (392602571824345306214365008408639006250000 : Int) = (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P01U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P01LogArgument = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := rfl
  have hInt23 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 = (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P01U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P01AtanArgument_exact : q11EdgeS001G025082P01U / q11EdgeS001G025082Y = q11EdgeS001G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P01U = N3.frac (1268795152389619639727) (626580060187319802500) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268795152389619639727 : Int) * 250632024074927921 * (71963504762500000000 : Int) = (1268795152389619639727 : Int) * 626580060187319802500 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P01U / q11EdgeS001G025082Y) = N3.frac (1268795152389619639727) (71963504762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P01AtanArgument = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hInt10 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268795152389619639727 : Int) * 71963504762500000000 = (1268795152389619639727 : Int) * 71963504762500000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P01U / q11EdgeS001G025082Y) = q11EdgeS001G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P01LogK : Int := 2
def q11EdgeS001G025082P01LogDown : Rat := ((141343090141 : Rat) / 137438953472)
def q11EdgeS001G025082P01LogUp : Rat := ((1130744721129 : Rat) / 1099511627776)
def q11EdgeS001G025082P01LogY : Rat := ((3904136669 : Rat) / 278782043613)
theorem q11EdgeS001G025082P01LogK_exact : logRed q11EdgeS001G025082P01LogArgument = q11EdgeS001G025082P01LogK := by
  have hBridge1 : q11EdgeS001G025082P01LogArgument = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := rfl
  have hInt2 : (392602571824345306214365008408639006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (187019044160744832955377149179640630507569 : Int) * 1615019884745100484352418120668997276634529 + (-769326277568962919499438330511775822834941 : Int) * 392602571824345306214365008408639006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P01LogArgument.num = (1615019884745100484352418120668997276634529 : Int) ∧ q11EdgeS001G025082P01LogArgument.den = (392602571824345306214365008408639006250000 : Nat) := N3.canonical hInt2 (187019044160744832955377149179640630507569) (-769326277568962919499438330511775822834941) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1615019884745100484352418120668997276634529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1615019884745100484352418120668997276634529 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1615019884745100484352418120668997276634529 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392602571824345306214365008408639006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392602571824345306214365008408639006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392602571824345306214365008408639006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1615019884745100484352418120668997276634529 : Int) * 1 * (1570410287297381224857460033634556025000000 : Int) = (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P01LogArgument / pow2z (2 : Int)) = N3.frac (1615019884745100484352418120668997276634529) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1615019884745100484352418120668997276634529 : Int) * 3 ≤ (4 : Int) * 1570410287297381224857460033634556025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436581494954223446372585772531232270096413 rfl
  have hBridge42 : (q11EdgeS001G025082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt45 : (2 : Int) * 1570410287297381224857460033634556025000000 ≤ (1615019884745100484352418120668997276634529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1704239079640539003342334294737879779903587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1615019884745100484352418120668997276634529 : Int) - (Nat.log2 392602571824345306214365008408639006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G025082P01LogDown_exact : rdn (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK) = q11EdgeS001G025082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogArgument = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := rfl
  have hInt10 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1615019884745100484352418120668997276634529 : Int) * 1 * (1570410287297381224857460033634556025000000 : Int) = (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK) = N3.frac (1615019884745100484352418120668997276634529) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570410287297381224857460033634556025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130744721128 : Int) * 1570410287297381224857460033634556025000000 ≤ (1615019884745100484352418120668997276634529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73650484861557816016432977424755637077504 rfl
  have hInt18 : (1615019884745100484352418120668997276634529 : Int) * 1099511627776 < ((1130744721128 : Int)+1) * 1570410287297381224857460033634556025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1496759802435823408841027056209800387922495 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK)) = N3.frac (1130744721128) 1099511627776 := root129_rdn_cert (1130744721128 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P01LogDown = N3.frac (141343090141) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130744721128 : Int) * 137438953472 = (141343090141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK)) = q11EdgeS001G025082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P01LogUp_exact : rup (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK) = q11EdgeS001G025082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogArgument = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := rfl
  have hInt10 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1615019884745100484352418120668997276634529 : Int) * 1 * (1570410287297381224857460033634556025000000 : Int) = (1615019884745100484352418120668997276634529 : Int) * 392602571824345306214365008408639006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK) = N3.frac (1615019884745100484352418120668997276634529) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570410287297381224857460033634556025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130744721129 : Int)-1) * 1570410287297381224857460033634556025000000 < (1615019884745100484352418120668997276634529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73650484861557816016432977424755637077503 rfl
  have hInt18 : (1615019884745100484352418120668997276634529 : Int) * 1099511627776 ≤ (1130744721129 : Int) * 1570410287297381224857460033634556025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496759802435823408841027056209800387922496 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK)) = N3.frac (1130744721129) 1099511627776 := root129_rup_cert (1130744721129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P01LogUp = N3.frac (1130744721129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130744721129 : Int) * 1099511627776 = (1130744721129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P01LogArgument / pow2z q11EdgeS001G025082P01LogK)) = q11EdgeS001G025082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P01LogY_exact : logCoordinate q11EdgeS001G025082P01LogDown = q11EdgeS001G025082P01LogY := by
  have hBridge1 : q11EdgeS001G025082P01LogDown = N3.frac (141343090141) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141343090141 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3904136669 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P01LogDown - (1 : Rat)) = N3.frac (3904136669) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141343090141 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278782043613 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P01LogDown + (1 : Rat)) = N3.frac (278782043613) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3904136669 : Int) * 137438953472 * (278782043613 : Int) = (3904136669 : Int) * 137438953472 * (278782043613 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P01LogDown - (1 : Rat)) / (q11EdgeS001G025082P01LogDown + (1 : Rat))) = N3.frac (3904136669) (278782043613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P01LogDown = ((q11EdgeS001G025082P01LogDown - (1 : Rat)) / (q11EdgeS001G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P01LogDown = N3.frac (3904136669) (278782043613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt23 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3904136669 : Int) * 278782043613 = (3904136669 : Int) * 278782043613 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P01LogDown = q11EdgeS001G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P01LogH0 : Rat := ((40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244 : Rat) / 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995)
def q11EdgeS001G025082P01LogH1 : Rat := ((173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209 : Rat) / 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355)
def q11EdgeS001G025082P01LogH2 : Rat := ((1338987702721188953333397637546479697275310329611839133365434845732384 : Rat) / 6694000639824223389538145115230543179964643469374646109387016264744795)
def q11EdgeS001G025082P01LogH3 : Rat := ((2461242252773189146191464420811702845490594085 : Rat) / 17226067730491910998166519167158431516559857511)
def q11EdgeS001G025082P01LogH4 : Rat := ((10556183787649617886068 : Rat) / 94990411805716330559051)
def q11EdgeS001G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P01LogP1 : Rat := ((15242283130230415561 : Rat) / 77719427841040634093769)
def q11EdgeS001G025082P01LogP2 : Rat := ((232327195022106715336692663190750944721 : Rat) / 6040309463938722038318130097575034427884625361)
def q11EdgeS001G025082P01LogP3 : Rat := ((3541196885379208965212757976363326440626141785669169203481 : Rat) / 469449395520140341603973813275908223010507464086014142736232309475609)
def q11EdgeS001G025082P01LogP4 : Rat := ((53975925546840007330163280895351396470119768178336259162144486957953997767841 : Rat) / 36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321)
def q11EdgeS001G025082P01LogP5 : Rat := ((822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801 : Rat) / 2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849)
def q11EdgeS001G025082P01LogP6 : Rat := ((12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361 : Rat) / 220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881)
theorem q11EdgeS001G025082P01LogH6_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 6 0 = q11EdgeS001G025082P01LogH6 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P01LogH5_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 5 1 = q11EdgeS001G025082P01LogH5 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77719427841040634093769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH6)) = q11EdgeS001G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 5 0 q11EdgeS001G025082P01LogH6 q11EdgeS001G025082P01LogH5 q11EdgeS001G025082P01LogH6_exact hBridge32
theorem q11EdgeS001G025082P01LogH4_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 4 2 = q11EdgeS001G025082P01LogH4 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH4 = N3.frac (10556183787649617886068) (94990411805716330559051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (854913706251446975031459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (1 : Int) * (854913706251446975031459 : Int) = (15242283130230415561 : Int) * 77719427841040634093769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH5) = N3.frac (15242283130230415561) (854913706251446975031459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (854913706251446975031459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94990411805716330559051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 854913706251446975031459 + (15242283130230415561 : Int) * 9) * (94990411805716330559051 : Int) = (10556183787649617886068 : Int) * 9 * 854913706251446975031459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH5)) = N3.frac (10556183787649617886068) (94990411805716330559051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94990411805716330559051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94990411805716330559051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10556183787649617886068 : Int) * 94990411805716330559051 = (10556183787649617886068 : Int) * 94990411805716330559051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH5)) = q11EdgeS001G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 4 1 q11EdgeS001G025082P01LogH5 q11EdgeS001G025082P01LogH4 q11EdgeS001G025082P01LogH5_exact hBridge32
theorem q11EdgeS001G025082P01LogH3_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 3 3 = q11EdgeS001G025082P01LogH3 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH3 = N3.frac (2461242252773189146191464420811702845490594085) (17226067730491910998166519167158431516559857511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH4 = N3.frac (10556183787649617886068) (94990411805716330559051) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94990411805716330559051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2460866818641701571166645595308347359508551073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (10556183787649617886068 : Int) * (2460866818641701571166645595308347359508551073 : Int) = (53633447355367860688403643336497997434716 : Int) * 77719427841040634093769 * 94990411805716330559051 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH4) = N3.frac (53633447355367860688403643336497997434716) (2460866818641701571166645595308347359508551073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2460866818641701571166645595308347359508551073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17226067730491910998166519167158431516559857511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2460866818641701571166645595308347359508551073 + (53633447355367860688403643336497997434716 : Int) * 7) * (17226067730491910998166519167158431516559857511 : Int) = (2461242252773189146191464420811702845490594085 : Int) * 7 * 2460866818641701571166645595308347359508551073 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH4)) = N3.frac (2461242252773189146191464420811702845490594085) (17226067730491910998166519167158431516559857511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17226067730491910998166519167158431516559857511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17226067730491910998166519167158431516559857511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461242252773189146191464420811702845490594085 : Int) * 17226067730491910998166519167158431516559857511 = (2461242252773189146191464420811702845490594085 : Int) * 17226067730491910998166519167158431516559857511 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH4)) = q11EdgeS001G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 3 2 q11EdgeS001G025082P01LogH4 q11EdgeS001G025082P01LogH3 q11EdgeS001G025082P01LogH4_exact hBridge32
theorem q11EdgeS001G025082P01LogH2_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 2 4 = q11EdgeS001G025082P01LogH2 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH2 = N3.frac (1338987702721188953333397637546479697275310329611839133365434845732384) (6694000639824223389538145115230543179964643469374646109387016264744795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH3 = N3.frac (2461242252773189146191464420811702845490594085) (17226067730491910998166519167158431516559857511) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17226067730491910998166519167158431516559857511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1338800127964844677907629023046108635992928693874929221877403252948959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (2461242252773189146191464420811702845490594085 : Int) * (1338800127964844677907629023046108635992928693874929221877403252948959 : Int) = (37514951268855085153722900074212256476327147381982297606318556685 : Int) * 77719427841040634093769 * 17226067730491910998166519167158431516559857511 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH3) = N3.frac (37514951268855085153722900074212256476327147381982297606318556685) (1338800127964844677907629023046108635992928693874929221877403252948959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1338800127964844677907629023046108635992928693874929221877403252948959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6694000639824223389538145115230543179964643469374646109387016264744795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1338800127964844677907629023046108635992928693874929221877403252948959 + (37514951268855085153722900074212256476327147381982297606318556685 : Int) * 5) * (6694000639824223389538145115230543179964643469374646109387016264744795 : Int) = (1338987702721188953333397637546479697275310329611839133365434845732384 : Int) * 5 * 1338800127964844677907629023046108635992928693874929221877403252948959 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH3)) = N3.frac (1338987702721188953333397637546479697275310329611839133365434845732384) (6694000639824223389538145115230543179964643469374646109387016264744795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6694000639824223389538145115230543179964643469374646109387016264744795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6694000639824223389538145115230543179964643469374646109387016264744795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1338987702721188953333397637546479697275310329611839133365434845732384 : Int) * 6694000639824223389538145115230543179964643469374646109387016264744795 = (1338987702721188953333397637546479697275310329611839133365434845732384 : Int) * 6694000639824223389538145115230543179964643469374646109387016264744795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH3)) = q11EdgeS001G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 2 3 q11EdgeS001G025082P01LogH3 q11EdgeS001G025082P01LogH2 q11EdgeS001G025082P01LogH3_exact hBridge32
theorem q11EdgeS001G025082P01LogH1_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 1 5 = q11EdgeS001G025082P01LogH1 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH1 = N3.frac (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209) (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH2 = N3.frac (1338987702721188953333397637546479697275310329611839133365434845732384) (6694000639824223389538145115230543179964643469374646109387016264744795) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6694000639824223389538145115230543179964643469374646109387016264744795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (1338987702721188953333397637546479697275310329611839133365434845732384 : Int) * (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) = (20409229672773157079630608055625879717358316385580075871816394500377019625870295715227424 : Int) * 77719427841040634093769 * 6694000639824223389538145115230543179964643469374646109387016264744795 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH2) = N3.frac (20409229672773157079630608055625879717358316385580075871816394500377019625870295715227424) (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 + (20409229672773157079630608055625879717358316385580075871816394500377019625870295715227424 : Int) * 3) * (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) = (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209 : Int) * 3 * 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH2)) = N3.frac (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209) (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209 : Int) * 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 = (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209 : Int) * 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH2)) = q11EdgeS001G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 1 4 q11EdgeS001G025082P01LogH2 q11EdgeS001G025082P01LogH1 q11EdgeS001G025082P01LogH2_exact hBridge32
theorem q11EdgeS001G025082P01LogH0_exact : hsum (q11EdgeS001G025082P01LogY ^ 2) 0 6 = q11EdgeS001G025082P01LogH0 := by
  have hBridge1 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt2 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge6 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge8 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P01LogH0 = N3.frac (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244) (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P01LogH1 = N3.frac (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209) (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355) := rfl
  have hInt19 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15242283130230415561 : Int) * (173438375794572294922667186304400601465287822400046309561956758454475867130575991338676788209 : Int) * (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) = (2643596829508172537122789904501796143824829837318023691079746226023840313313529489850392452738055967322854920249 : Int) * 77719427841040634093769 * 520253899694698565296762667089034926756711392250982188458254826179926470332850363128884682355 := rfl
  have hBridge23 : ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH1) = N3.frac (2643596829508172537122789904501796143824829837318023691079746226023840313313529489850392452738055967322854920249) (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 + (2643596829508172537122789904501796143824829837318023691079746226023840313313529489850392452738055967322854920249 : Int) * 1) * (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) = (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244 : Int) * 1 * 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH1)) = N3.frac (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244) (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244 : Int) * 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 = (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244 : Int) * 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P01LogY ^ 2) * q11EdgeS001G025082P01LogH1)) = q11EdgeS001G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 0 5 q11EdgeS001G025082P01LogH1 q11EdgeS001G025082P01LogH0 q11EdgeS001G025082P01LogH1_exact hBridge32
theorem q11EdgeS001G025082P01LogP0_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P01LogP0 := by
  have hBridge1 : q11EdgeS001G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P01LogP1_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P01LogP1 := by
  have hBridge1 : q11EdgeS001G025082P01LogP1 = N3.frac (15242283130230415561) (77719427841040634093769) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15242283130230415561 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 1 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP0 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15242283130230415561 : Int) * 77719427841040634093769 = (15242283130230415561 : Int) * 77719427841040634093769 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP0 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 0 q11EdgeS001G025082P01LogP0 q11EdgeS001G025082P01LogP1 q11EdgeS001G025082P01LogP0_exact hBridge19
theorem q11EdgeS001G025082P01LogP2_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P01LogP2 := by
  have hBridge1 : q11EdgeS001G025082P01LogP2 = N3.frac (232327195022106715336692663190750944721) (6040309463938722038318130097575034427884625361) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP1 = N3.frac (15242283130230415561) (77719427841040634093769) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6040309463938722038318130097575034427884625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15242283130230415561 : Int) * (15242283130230415561 : Int) * (6040309463938722038318130097575034427884625361 : Int) = (232327195022106715336692663190750944721 : Int) * 77719427841040634093769 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP1 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (232327195022106715336692663190750944721) (6040309463938722038318130097575034427884625361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6040309463938722038318130097575034427884625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6040309463938722038318130097575034427884625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232327195022106715336692663190750944721 : Int) * 6040309463938722038318130097575034427884625361 = (232327195022106715336692663190750944721 : Int) * 6040309463938722038318130097575034427884625361 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP1 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 1 q11EdgeS001G025082P01LogP1 q11EdgeS001G025082P01LogP2 q11EdgeS001G025082P01LogP1_exact hBridge19
theorem q11EdgeS001G025082P01LogP3_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P01LogP3 := by
  have hBridge1 : q11EdgeS001G025082P01LogP3 = N3.frac (3541196885379208965212757976363326440626141785669169203481) (469449395520140341603973813275908223010507464086014142736232309475609) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP2 = N3.frac (232327195022106715336692663190750944721) (6040309463938722038318130097575034427884625361) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (6040309463938722038318130097575034427884625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469449395520140341603973813275908223010507464086014142736232309475609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232327195022106715336692663190750944721 : Int) * (15242283130230415561 : Int) * (469449395520140341603973813275908223010507464086014142736232309475609 : Int) = (3541196885379208965212757976363326440626141785669169203481 : Int) * 6040309463938722038318130097575034427884625361 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP2 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (3541196885379208965212757976363326440626141785669169203481) (469449395520140341603973813275908223010507464086014142736232309475609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469449395520140341603973813275908223010507464086014142736232309475609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469449395520140341603973813275908223010507464086014142736232309475609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3541196885379208965212757976363326440626141785669169203481 : Int) * 469449395520140341603973813275908223010507464086014142736232309475609 = (3541196885379208965212757976363326440626141785669169203481 : Int) * 469449395520140341603973813275908223010507464086014142736232309475609 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP2 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 2 q11EdgeS001G025082P01LogP2 q11EdgeS001G025082P01LogP3 q11EdgeS001G025082P01LogP2_exact hBridge19
theorem q11EdgeS001G025082P01LogP4_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P01LogP4 := by
  have hBridge1 : q11EdgeS001G025082P01LogP4 = N3.frac (53975925546840007330163280895351396470119768178336259162144486957953997767841) (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP3 = N3.frac (3541196885379208965212757976363326440626141785669169203481) (469449395520140341603973813275908223010507464086014142736232309475609) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (469449395520140341603973813275908223010507464086014142736232309475609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3541196885379208965212757976363326440626141785669169203481 : Int) * (15242283130230415561 : Int) * (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 : Int) = (53975925546840007330163280895351396470119768178336259162144486957953997767841 : Int) * 469449395520140341603973813275908223010507464086014142736232309475609 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP3 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (53975925546840007330163280895351396470119768178336259162144486957953997767841) (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53975925546840007330163280895351396470119768178336259162144486957953997767841 : Int) * 36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 = (53975925546840007330163280895351396470119768178336259162144486957953997767841 : Int) * 36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP3 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 3 q11EdgeS001G025082P01LogP3 q11EdgeS001G025082P01LogP4 q11EdgeS001G025082P01LogP3_exact hBridge19
theorem q11EdgeS001G025082P01LogP5_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P01LogP5 := by
  have hBridge1 : q11EdgeS001G025082P01LogP5 = N3.frac (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801) (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP4 = N3.frac (53975925546840007330163280895351396470119768178336259162144486957953997767841) (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53975925546840007330163280895351396470119768178336259162144486957953997767841 : Int) * (15242283130230415561 : Int) * (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 : Int) = (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801 : Int) * 36485338420147691592240498730919332525795344391627322307462026771059778438927168323324380321 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP4 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801) (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801 : Int) * 2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 = (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801 : Int) * 2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP4 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 4 q11EdgeS001G025082P01LogP4 q11EdgeS001G025082P01LogP5 q11EdgeS001G025082P01LogP4_exact hBridge19
theorem q11EdgeS001G025082P01LogP6_exact : (q11EdgeS001G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P01LogP6 := by
  have hBridge1 : q11EdgeS001G025082P01LogP6 = N3.frac (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361) (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881) := rfl
  have hBridge2 : q11EdgeS001G025082P01LogP5 = N3.frac (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801) (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849) := rfl
  have hBridge3 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hInt4 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge8 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge10 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge9.trans hBridge8
  have hInt11 : (2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (822716339401172361702993488602889570427551065893961660616464145383214151418294684630199831773801 : Int) * (15242283130230415561 : Int) * (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 : Int) = (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361 : Int) * 2835619626600616005928415816254525133168667041236251780274157638354134474925869715291661864591411526340767332319849 * 77719427841040634093769 := rfl
  have hBridge15 : (q11EdgeS001G025082P01LogP5 * (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361) (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361 : Int) * 220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 = (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361 : Int) * 220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 := rfl
  have hBridge19 : (q11EdgeS001G025082P01LogP5 * (q11EdgeS001G025082P01LogY ^ 2)) = q11EdgeS001G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01LogY ^ 2) 5 q11EdgeS001G025082P01LogP5 q11EdgeS001G025082P01LogP6 q11EdgeS001G025082P01LogP5_exact hBridge19
def q11EdgeS001G025082P01LogPositive : QI := ⟨((1555044479961 : Rat) / 1099511627776), ((1555044479963 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P01LogPositive_exact : logPos q11EdgeS001G025082P01LogArgument q11EdgeS001G025082P01LogK = q11EdgeS001G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P01LogArgument q11EdgeS001G025082P01LogK q11EdgeS001G025082P01LogDown q11EdgeS001G025082P01LogUp q11EdgeS001G025082P01LogY q11EdgeS001G025082P01LogH0 q11EdgeS001G025082P01LogP6 q11EdgeS001G025082P01LogPositive
    q11EdgeS001G025082P01LogDown_exact q11EdgeS001G025082P01LogUp_exact q11EdgeS001G025082P01LogY_exact q11EdgeS001G025082P01LogH0_exact q11EdgeS001G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01LogDown = N3.frac (141343090141) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G025082P01LogUp = N3.frac (1130744721129) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P01LogY = N3.frac (3904136669) (278782043613) := rfl
  have hBridge7 : q11EdgeS001G025082P01LogH0 = N3.frac (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244) (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995) := rfl
  have hBridge8 : q11EdgeS001G025082P01LogP6 = N3.frac (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361) (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141343090141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141343090140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278782043613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278782043612 rfl
  have hInt15 : (0 : Int) * 278782043613 ≤ (3904136669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3904136669 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G025082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3904136669 : Int) * (40436479013171625294108977947607915732067410417835723038711475700534978390182196506796880683848791301937523704666244 : Int) * (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) = (157869540480572276301058770487368424644226356192145057933561578793561072050232902973149409612631862173222537042444209606901236 : Int) * 278782043613 * 40433835416342117121571855157703413935923585587998405015020395954308954549868882977307030291396053245970200849745995 := rfl
  have hBridge21 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0) = N3.frac (157869540480572276301058770487368424644226356192145057933561578793561072050232902973149409612631862173222537042444209606901236) (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (157869540480572276301058770487368424644226356192145057933561578793561072050232902973149409612631862173222537042444209606901236 : Int) * (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) = (315739080961144552602117540974736849288452712384290115867123157587122144100465805946298819225263724346445074084888419213802472 : Int) * 1 * 11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) = N3.frac (315739080961144552602117540974736849288452712384290115867123157587122144100465805946298819225263724346445074084888419213802472) (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61438749227561018847692406140815574879700656975553727576374879764249013214214450210910278332419599078163374022224597342663690250628638094992449383053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3904136669 : Int) * (12540075381019410437894783255611161128636590405480163377185221985967866637235197493589750499797030530057395982517361 : Int) * (61438749227561018847692406140815574879700656975553727576374879764249013214214450210910278332419599078163374022224597342663690250628638094992449383053 : Int) = (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 278782043613 * 220382734954225162632703647440334738485202442842147584498971515415644881634015924652860501923418759791166586257635969640744905728565920881 := rfl
  have hBridge31 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) = N3.frac (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509) (61438749227561018847692406140815574879700656975553727576374879764249013214214450210910278332419599078163374022224597342663690250628638094992449383053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278782043613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3904136669 : Int) * (3904136669 : Int) * (77719427841040634093769 : Int) = (15242283130230415561 : Int) * 278782043613 * 278782043613 := rfl
  have hBridge36 : (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) = N3.frac (15242283130230415561) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G025082P01LogY ^ 2) = (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogY) := pow_two q11EdgeS001G025082P01LogY
  have hBridge38 : (q11EdgeS001G025082P01LogY ^ 2) = N3.frac (15242283130230415561) (77719427841040634093769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77719427841040634093769 - (15242283130230415561 : Int) * 1) * (77719427841040634093769 : Int) = (77704185557910403678208 : Int) * 1 * 77719427841040634093769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2)) = N3.frac (77704185557910403678208) (77719427841040634093769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61438749227561018847692406140815574879700656975553727576374879764249013214214450210910278332419599078163374022224597342663690250628638094992449383053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77719427841040634093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61426699900424835296603189679071846566952291693729547839543613382345314875092653037466060263505573634089853656796176702034654206100836795375362768896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77704185557910403678208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 77719427841040634093769 * (61426699900424835296603189679071846566952291693729547839543613382345314875092653037466060263505573634089853656796176702034654206100836795375362768896 : Int) = (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 61438749227561018847692406140815574879700656975553727576374879764249013214214450210910278332419599078163374022224597342663690250628638094992449383053 * (77704185557910403678208 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))) = N3.frac (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509) (61426699900424835296603189679071846566952291693729547839543613382345314875092653037466060263505573634089853656796176702034654206100836795375362768896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61426699900424835296603189679071846566952291693729547839543613382345314875092653037466060263505573634089853656796176702034654206100836795375362768896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * (30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 : Int) = (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 1 * 61426699900424835296603189679071846566952291693729547839543613382345314875092653037466060263505573634089853656796176702034654206100836795375362768896 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2)))) = N3.frac (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509) (30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G025082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G025082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G025082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G025082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130744721129 : Int) * 137438953472 - (141343090141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130744721128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141343090141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1130744721128 : Int) = (1 : Int) * 1099511627776 * (141343090141 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) / q11EdgeS001G025082P01LogDown) = N3.frac (1) (1130744721128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((315739080961144552602117540974736849288452712384290115867123157587122144100465805946298819225263724346445074084888419213802472 : Int) * 30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 - (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935) * (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) = (2737292147280989878368458516119552053038765543228662168093283275418788638611763471832316745216321943058048502262275634413350899417461341114312012491 : Int) * 11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 * 30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) = N3.frac (2737292147280989878368458516119552053038765543228662168093283275418788638611763471832316745216321943058048502262275634413350899417461341114312012491) (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G025082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2737292147280989878368458516119552053038765543228662168093283275418788638611763471832316745216321943058048502262275634413350899417461341114312012491 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880) * (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Int) = (13180916944572605342106622899670750655739268470095072069915722698424210105905902919752626988768145443360676465391477763502528726994764117031804409029896143782210267 : Int) * 97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogK : Rat) * L2.lo)) = N3.frac (13180916944572605342106622899670750655739268470095072069915722698424210105905902919752626988768145443360676465391477763502528726994764117031804409029896143782210267) (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((315739080961144552602117540974736849288452712384290115867123157587122144100465805946298819225263724346445074084888419213802472 : Int) * 30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 + (48958168127062026891346370472038734167977538577168684392979703160322151594131655312180637368818663949709586329999312009210509 : Int) * 11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935) * (1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680 : Int) = (30110213620090888662056470749083966925308815221448326560417874457307076832636906769376706747991130589510386169500849285023339564635174704098076873031 : Int) * 11272227268479552108314798947688192136803641024828709596271853945018687722597981717611201807987486614674134749792257638062079935 * 30713349950212417648301594839535923283476145846864773919771806691172657437546326518733030131752786817044926828398088351017327103050418397687681384448 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) = N3.frac (30110213620090888662056470749083966925308815221448326560417874457307076832636906769376706747991130589510386169500849285023339564635174704098076873031) (1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130744721128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30110213620090888662056470749083966925308815221448326560417874457307076832636906769376706747991130589510386169500849285023339564635174704098076873031 : Int) * 1130744721128 + (1 : Int) * 1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680) * (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) = (2737292147367414597821489101133145925516316887959055928417149397367252429936702852666620705624591542069948019895522191933115630665084419694284393781 : Int) * 1074967248257434617690555819383757314921665104640267087192013234191043010314121428155656054611347538596572438993933092285606448606764643919068848455680 * 1130744721128 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) / q11EdgeS001G025082P01LogDown)) = N3.frac (2737292147367414597821489101133145925516316887959055928417149397367252429936702852666620705624591542069948019895522191933115630665084419694284393781) (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G025082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2737292147367414597821489101133145925516316887959055928417149397367252429936702852666620705624591542069948019895522191933115630665084419694284393781 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880) * (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Int) = (13180916944580847445649759417730085860059952178553034851591285622468677302621503710795643505584711290284523722859860921491948810835842788998278327349975680981734693 : Int) * 97724295296130419790050529034887028629242282240024280653819384926458455483101948014150550419213412599688403544903008389600586236978603992642622586880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) / q11EdgeS001G025082P01LogDown)) + ((q11EdgeS001G025082P01LogK : Rat) * L2.hi)) = N3.frac (13180916944580847445649759417730085860059952178553034851591285622468677302621503710795643505584711290284523722859860921491948810835842788998278327349975680981734693) (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555044479961 : Int) * 9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 ≤ (13180916944572605342106622899670750655739268470095072069915722698424210105905902919752626988768145443360676465391477763502528726994764117031804409029896143782210267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811659942505448962411366412154885431334743911553606706665540778323142429110535299540075458731743102599642637245458740662438298389049790229254098203351900269576192 rfl
  have hInt114 : (13180916944572605342106622899670750655739268470095072069915722698424210105905902919752626988768145443360676465391477763502528726994764117031804409029896143782210267 : Int) * 1099511627776 < ((1555044479961 : Int)+1) * 9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7508055108776520088000862080094320027234046737862771376927769093966367867053209437527199628549809460084264255998617834578706476713432432579833901796648099730423807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogK : Rat) * L2.lo))) = N3.frac (1555044479961) 1099511627776 := root129_rdn_cert (1555044479961 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555044479963 : Int)-1) * 9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 < (13180916944580847445649759417730085860059952178553034851591285622468677302621503710795643505584711290284523722859860921491948810835842788998278327349975680981734693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1554233574235849916007608974962172564624830211060323960318607773439458826447121804708792324977530911371074639812037935792098632820644398579685430241198024601632767 rfl
  have hInt118 : (13180916944580847445649759417730085860059952178553034851591285622468677302621503710795643505584711290284523722859860921491948810835842788998278327349975680981734693 : Int) * 1099511627776 ≤ (1555044479963 : Int) * 9319715051281969050412228492249205458568790649416378083593309872289510296163744737067275087281552562683906893244076575241144775102482222809088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7765481477046119134404619517287032893943960438356054123274702098850051469716622932358482762304021651312832253432038639449046142281837824229402569758801975398367232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) / q11EdgeS001G025082P01LogDown)) + ((q11EdgeS001G025082P01LogK : Rat) * L2.hi))) = N3.frac (1555044479963) 1099511627776 := root129_rup_cert (1555044479963 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G025082P01LogPositive.lo = N3.frac (1555044479961) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G025082P01LogPositive.hi = N3.frac (1555044479963) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555044479961 : Int) * 1099511627776 = (1555044479961 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogK : Rat) * L2.lo))) = q11EdgeS001G025082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555044479963 : Int) * 1099511627776 = (1555044479963 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P01LogY * q11EdgeS001G025082P01LogP6) / ((1 : Rat) - (q11EdgeS001G025082P01LogY ^ 2))))) + ((q11EdgeS001G025082P01LogUp - q11EdgeS001G025082P01LogDown) / q11EdgeS001G025082P01LogDown)) + ((q11EdgeS001G025082P01LogK : Rat) * L2.hi))) = q11EdgeS001G025082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G025082P01LogValue : QI := ⟨((1555044479961 : Rat) / 1099511627776), ((1555044479963 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P01LogValue_exact : logI q11EdgeS001G025082P01LogArgument = q11EdgeS001G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P01LogArgument q11EdgeS001G025082P01LogK q11EdgeS001G025082P01LogPositive q11EdgeS001G025082P01LogValue q11EdgeS001G025082P01LogK_exact q11EdgeS001G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01LogArgument = N3.frac (1615019884745100484352418120668997276634529) (392602571824345306214365008408639006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392602571824345306214365008408639006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392602571824345306214365008408639006249999 rfl
  have hInt7 : (0 : Int) * 392602571824345306214365008408639006250000 < (1615019884745100484352418120668997276634529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1615019884745100484352418120668997276634528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P01LogPositive.lo = N3.frac (1555044479961) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082P01LogPositive.hi = N3.frac (1555044479963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082P01LogValue.lo = N3.frac (1555044479961) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082P01LogValue.hi = N3.frac (1555044479963) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555044479961 : Int) * 1099511627776 = (1555044479961 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082P01LogPositive.lo = q11EdgeS001G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555044479963 : Int) * 1099511627776 = (1555044479963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082P01LogPositive.hi = q11EdgeS001G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P01AtanMagnitude : Rat := ((1268795152389619639727 : Rat) / 71963504762500000000)
def q11EdgeS001G025082P01AtanReduced : Rat := ((71963504762500000000 : Rat) / 1268795152389619639727)
def q11EdgeS001G025082P01AtanRatio : Rat := ((71963504762500000000 : Rat) / 1268795152389619639727)
def q11EdgeS001G025082P01AtanDown : Rat := ((62362084307 : Rat) / 1099511627776)
def q11EdgeS001G025082P01AtanUp : Rat := ((15590521077 : Rat) / 274877906944)
def q11EdgeS001G025082P01AtanIndex : Nat := 0
theorem q11EdgeS001G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P01AtanArgument = q11EdgeS001G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P01AtanArgument = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (71963504762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71963504762499999999 rfl
  have hInt5 : (0 : Int) * 71963504762500000000 ≤ (1268795152389619639727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268795152389619639727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P01AtanMagnitude = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hInt8 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268795152389619639727 : Int) * 71963504762500000000 = (1268795152389619639727 : Int) * 71963504762500000000 := rfl
  have hBridge11 : q11EdgeS001G025082P01AtanArgument = q11EdgeS001G025082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P01AtanMagnitude = q11EdgeS001G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P01AtanMagnitude = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (71963504762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71963504762499999999 rfl
  have hInt5 : (1 : Int) * 71963504762500000000 < (1268795152389619639727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196831647627119639726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (71963504762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 71963504762500000000 * (1268795152389619639727 : Int) = (71963504762500000000 : Int) * 1 * (1268795152389619639727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P01AtanMagnitude) = N3.frac (71963504762500000000) (1268795152389619639727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P01AtanReduced = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hInt14 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (71963504762500000000 : Int) * 1268795152389619639727 = (71963504762500000000 : Int) * 1268795152389619639727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P01AtanMagnitude) = q11EdgeS001G025082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P01AtanIndex_exact : atIdx q11EdgeS001G025082P01AtanReduced = q11EdgeS001G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P01AtanReduced = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1268795152389619639727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268795152389619639726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (71963504762500000000 : Int) * 8 < (1 : Int) * 1268795152389619639727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693087114289619639726 rfl
  have hBridge13 : q11EdgeS001G025082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P01AtanIndex]
theorem q11EdgeS001G025082P01AtanRatio_exact : (q11EdgeS001G025082P01AtanReduced - (q11EdgeS001G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P01AtanReduced * ((q11EdgeS001G025082P01AtanIndex : Rat) / 4)) = q11EdgeS001G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P01AtanReduced = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((71963504762500000000 : Int) * 1 - (0 : Int) * 1268795152389619639727) * (1268795152389619639727 : Int) = (71963504762500000000 : Int) * 1268795152389619639727 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P01AtanReduced - ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (71963504762500000000) (1268795152389619639727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71963504762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268795152389619639727 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P01AtanReduced * ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P01AtanReduced * ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (71963504762500000000 : Int) * 1 * (1268795152389619639727 : Int) = (71963504762500000000 : Int) * 1268795152389619639727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P01AtanReduced - ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P01AtanReduced * ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (71963504762500000000) (1268795152389619639727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P01AtanRatio = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hInt35 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1268795152389619639727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (71963504762500000000 : Int) * 1268795152389619639727 = (71963504762500000000 : Int) * 1268795152389619639727 := rfl
  have hBridge38 : ((q11EdgeS001G025082P01AtanReduced - ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P01AtanReduced * ((q11EdgeS001G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P01AtanDown_exact : rdn q11EdgeS001G025082P01AtanRatio = q11EdgeS001G025082P01AtanDown := by
  have hBridge1 : q11EdgeS001G025082P01AtanRatio = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hInt2 : 0 < (1268795152389619639727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62362084307 : Int) * 1268795152389619639727 ≤ (71963504762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247930798881859535811 rfl
  have hInt4 : (71963504762500000000 : Int) * 1099511627776 < ((62362084307 : Int)+1) * 1268795152389619639727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020864353507760103915 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P01AtanRatio) = N3.frac (62362084307) 1099511627776 := root129_rdn_cert (62362084307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62362084307 : Int) * 1099511627776 = (62362084307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P01AtanRatio) = q11EdgeS001G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P01AtanUp_exact : rup q11EdgeS001G025082P01AtanRatio = q11EdgeS001G025082P01AtanUp := by
  have hBridge1 : q11EdgeS001G025082P01AtanRatio = N3.frac (71963504762500000000) (1268795152389619639727) := rfl
  have hInt2 : 0 < (1268795152389619639727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62362084308 : Int)-1) * 1268795152389619639727 < (71963504762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247930798881859535810 rfl
  have hInt4 : (71963504762500000000 : Int) * 1099511627776 ≤ (62362084308 : Int) * 1268795152389619639727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1020864353507760103916 rfl
  have hBridge5 : (rup q11EdgeS001G025082P01AtanRatio) = N3.frac (62362084308) 1099511627776 := root129_rup_cert (62362084308 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P01AtanUp = N3.frac (15590521077) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62362084308 : Int) * 274877906944 = (15590521077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P01AtanRatio) = q11EdgeS001G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P01AtanH0 : Rat := ((8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G025082P01AtanH1 : Rat := ((2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G025082P01AtanH2 : Rat := ((1221618544461521675036325105947236325200909879729811523190148756593623997213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G025082P01AtanH3 : Rat := ((144327595727428060692451154606229197035300034888239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G025082P01AtanH4 : Rat := ((13263182749728900540735695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P01AtanP1 : Rat := ((3889029559113375670249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P01AtanP2 : Rat := ((15124550911657577146752449822986409983722001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P01AtanP3 : Rat := ((58819825563751471306867460013850950114351396366350346043062448249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P01AtanP4 : Rat := ((228752040279322047989367499027392884650625568874461741468292581755854082277793251444001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P01AtanP5 : Rat := ((889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P01AtanP6 : Rat := ((3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P01AtanH6_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 6 0 = q11EdgeS001G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P01AtanH5_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 5 1 = q11EdgeS001G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3889029559113375670249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH6)) = q11EdgeS001G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 5 0 q11EdgeS001G025082P01AtanH6 q11EdgeS001G025082P01AtanH5 q11EdgeS001G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55691a5a76f3776d : q11EdgeS001G025082P01AtanH4 = N3.frac (13263182749728900540735695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanH4_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 4 2 = q11EdgeS001G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH4 = N3.frac (13263182749728900540735695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55691a5a76f3776d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3889029559113375670249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3889029559113375670249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH5) = N3.frac (-3889029559113375670249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3889029559113375670249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263182749728900540735695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH5)) = N3.frac (13263182749728900540735695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263182749728900540735695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263182749728900540735695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH5)) = q11EdgeS001G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 4 1 q11EdgeS001G025082P01AtanH5 q11EdgeS001G025082P01AtanH4 q11EdgeS001G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4fb76e8d7a5efc4d : q11EdgeS001G025082P01AtanH3 = N3.frac (144327595727428060692451154606229197035300034888239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanH3_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 3 3 = q11EdgeS001G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH3 = N3.frac (144327595727428060692451154606229197035300034888239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fb76e8d7a5efc4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH4 = N3.frac (13263182749728900540735695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55691a5a76f3776d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3889029559113375670249 : Int) * (13263182749728900540735695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51580909761618315673377690383260272948183838055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH4) = N3.frac (-51580909761618315673377690383260272948183838055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51580909761618315673377690383260272948183838055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144327595727428060692451154606229197035300034888239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH4)) = N3.frac (144327595727428060692451154606229197035300034888239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144327595727428060692451154606229197035300034888239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144327595727428060692451154606229197035300034888239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH4)) = q11EdgeS001G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 3 2 q11EdgeS001G025082P01AtanH4 q11EdgeS001G025082P01AtanH3 q11EdgeS001G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc50b7d054dab386 : q11EdgeS001G025082P01AtanH2 = N3.frac (1221618544461521675036325105947236325200909879729811523190148756593623997213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanH2_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 2 4 = q11EdgeS001G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH2 = N3.frac (1221618544461521675036325105947236325200909879729811523190148756593623997213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc50b7d054dab386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH3 = N3.frac (144327595727428060692451154606229197035300034888239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fb76e8d7a5efc4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3889029559113375670249 : Int) * (144327595727428060692451154606229197035300034888239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-561294285979733072980012413521241253507292160998482957624868180432301511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH3) = N3.frac (-561294285979733072980012413521241253507292160998482957624868180432301511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-561294285979733072980012413521241253507292160998482957624868180432301511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221618544461521675036325105947236325200909879729811523190148756593623997213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH3)) = N3.frac (1221618544461521675036325105947236325200909879729811523190148756593623997213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221618544461521675036325105947236325200909879729811523190148756593623997213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221618544461521675036325105947236325200909879729811523190148756593623997213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH3)) = q11EdgeS001G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 2 3 q11EdgeS001G025082P01AtanH3 q11EdgeS001G025082P01AtanH2 q11EdgeS001G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63ccebc4fef953e7 : q11EdgeS001G025082P01AtanH1 = N3.frac (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanH1_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 1 5 = q11EdgeS001G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH1 = N3.frac (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63ccebc4fef953e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH2 = N3.frac (1221618544461521675036325105947236325200909879729811523190148756593623997213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc50b7d054dab386
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3889029559113375670249 : Int) * (1221618544461521675036325105947236325200909879729811523190148756593623997213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4750910629371915353602393562460293293373508990363224834384315852467826598045906697870914383016037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH2) = N3.frac (-4750910629371915353602393562460293293373508990363224834384315852467826598045906697870914383016037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4750910629371915353602393562460293293373508990363224834384315852467826598045906697870914383016037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH2)) = N3.frac (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH2)) = q11EdgeS001G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 1 4 q11EdgeS001G025082P01AtanH2 q11EdgeS001G025082P01AtanH1 q11EdgeS001G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6119fc0194ec1048 : q11EdgeS001G025082P01AtanH0 = N3.frac (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanH0_exact : hsum (-q11EdgeS001G025082P01AtanDown ^ 2) 0 6 = q11EdgeS001G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge8 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (-3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P01AtanH0 = N3.frac (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6119fc0194ec1048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P01AtanH1 = N3.frac (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63ccebc4fef953e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3889029559113375670249 : Int) * (2462314115859279229812647677063372399072750214331570724454448741182195956678593928578650296028729243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9576012380398854122425260471398195009303022524752224135963995539913870300954681046014399212103334852458733277884871391507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH1) = N3.frac (-9576012380398854122425260471398195009303022524752224135963995539913870300954681046014399212103334852458733277884871391507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9576012380398854122425260471398195009303022524752224135963995539913870300954681046014399212103334852458733277884871391507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH1)) = N3.frac (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P01AtanDown ^ 2)) * q11EdgeS001G025082P01AtanH1)) = q11EdgeS001G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P01AtanDown ^ 2) 0 5 q11EdgeS001G025082P01AtanH1 q11EdgeS001G025082P01AtanH0 q11EdgeS001G025082P01AtanH1_exact hBridge33
theorem q11EdgeS001G025082P01AtanP0_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_697cc5be55af88f9 : q11EdgeS001G025082P01AtanP1 = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP1_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP1 = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_697cc5be55af88f9
  have hBridge2 : q11EdgeS001G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP0 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3889029559113375670249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3889029559113375670249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP0 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 0 q11EdgeS001G025082P01AtanP0 q11EdgeS001G025082P01AtanP1 q11EdgeS001G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d8caf87a80ec602 : q11EdgeS001G025082P01AtanP2 = N3.frac (15124550911657577146752449822986409983722001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP2_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP2 = N3.frac (15124550911657577146752449822986409983722001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d8caf87a80ec602
  have hBridge2 : q11EdgeS001G025082P01AtanP1 = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_697cc5be55af88f9
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3889029559113375670249 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15124550911657577146752449822986409983722001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP1 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (15124550911657577146752449822986409983722001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15124550911657577146752449822986409983722001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15124550911657577146752449822986409983722001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP1 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 1 q11EdgeS001G025082P01AtanP1 q11EdgeS001G025082P01AtanP2 q11EdgeS001G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddccf6faf95697be : q11EdgeS001G025082P01AtanP3 = N3.frac (58819825563751471306867460013850950114351396366350346043062448249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP3_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP3 = N3.frac (58819825563751471306867460013850950114351396366350346043062448249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddccf6faf95697be
  have hBridge2 : q11EdgeS001G025082P01AtanP2 = N3.frac (15124550911657577146752449822986409983722001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d8caf87a80ec602
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15124550911657577146752449822986409983722001 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (58819825563751471306867460013850950114351396366350346043062448249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP2 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (58819825563751471306867460013850950114351396366350346043062448249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58819825563751471306867460013850950114351396366350346043062448249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (58819825563751471306867460013850950114351396366350346043062448249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP2 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 2 q11EdgeS001G025082P01AtanP2 q11EdgeS001G025082P01AtanP3 q11EdgeS001G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_563d593a7ca354be : q11EdgeS001G025082P01AtanP4 = N3.frac (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP4_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP4 = N3.frac (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_563d593a7ca354be
  have hBridge2 : q11EdgeS001G025082P01AtanP3 = N3.frac (58819825563751471306867460013850950114351396366350346043062448249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddccf6faf95697be
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58819825563751471306867460013850950114351396366350346043062448249 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP3 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP3 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 3 q11EdgeS001G025082P01AtanP3 q11EdgeS001G025082P01AtanP4 q11EdgeS001G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8953cb8116bdb839 : q11EdgeS001G025082P01AtanP5 = N3.frac (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP5_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP5 = N3.frac (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8953cb8116bdb839
  have hBridge2 : q11EdgeS001G025082P01AtanP4 = N3.frac (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_563d593a7ca354be
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228752040279322047989367499027392884650625568874461741468292581755854082277793251444001 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP4 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP4 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 4 q11EdgeS001G025082P01AtanP4 q11EdgeS001G025082P01AtanP5 q11EdgeS001G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bad6dd2a8080710c : q11EdgeS001G025082P01AtanP6 = N3.frac (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanP6_exact : (q11EdgeS001G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P01AtanP6 = N3.frac (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bad6dd2a8080710c
  have hBridge2 : q11EdgeS001G025082P01AtanP5 = N3.frac (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8953cb8116bdb839
  have hBridge3 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62362084307 : Int) * (62362084307 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3889029559113375670249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P01AtanDown ^ 2) = (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanDown) := pow_two q11EdgeS001G025082P01AtanDown
  have hBridge10 : (q11EdgeS001G025082P01AtanDown ^ 2) = N3.frac (3889029559113375670249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (889623446353776976998561103797552562140367749102290290853084924187016076107360590014126924716671600465226249 : Int) * (3889029559113375670249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P01AtanP5 * (q11EdgeS001G025082P01AtanDown ^ 2)) = N3.frac (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P01AtanP5 * (q11EdgeS001G025082P01AtanDown ^ 2)) = q11EdgeS001G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P01AtanDown ^ 2) 5 q11EdgeS001G025082P01AtanP5 q11EdgeS001G025082P01AtanP6 q11EdgeS001G025082P01AtanP5_exact hBridge19
def q11EdgeS001G025082P01AtanSeries : QI := ⟨((8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Rat) / (45045 * 2 ^ 520)), ((8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P01AtanShifted : QI := ⟨((8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Rat) / (45045 * 2 ^ 520)), ((8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P01AtanPositive : QI := ⟨((4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G025082P01AtanValue : QI := ⟨((1664813484577 : Rat) / 1099511627776), ((1664813484579 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6c605c90c88c2eab : q11EdgeS001G025082P01AtanSeries.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbc202f7d4f3479c : q11EdgeS001G025082P01AtanSeries.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanSeries_exact : atser q11EdgeS001G025082P01AtanRatio = q11EdgeS001G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P01AtanRatio q11EdgeS001G025082P01AtanDown q11EdgeS001G025082P01AtanUp q11EdgeS001G025082P01AtanH0 q11EdgeS001G025082P01AtanP6 q11EdgeS001G025082P01AtanSeries
    q11EdgeS001G025082P01AtanDown_exact q11EdgeS001G025082P01AtanUp_exact q11EdgeS001G025082P01AtanH0_exact q11EdgeS001G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01AtanDown = N3.frac (62362084307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P01AtanUp = N3.frac (15590521077) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082P01AtanH0 = N3.frac (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6119fc0194ec1048
  have hBridge7 : q11EdgeS001G025082P01AtanP6 = N3.frac (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bad6dd2a8080710c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62362084307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62362084307 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62362084307 : Int) * (8937919815190739409035334670519037949543127549628507247822270674873430139987400058345706749903574251072945757607685193156333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (557387309044130750311928898264868312057940932382387295519252985978630636944169054356291683288985661566045428542768450646730817976966231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) = N3.frac (557387309044130750311928898264868312057940932382387295519252985978630636944169054356291683288985661566045428542768450646730817976966231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62362084307 : Int) * (3459771879350151089340651993076225987471703264327574071300170226287013221258739291088629839576083290773412841110862757197803166001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) = N3.frac (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat)) = N3.frac (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((557387309044130750311928898264868312057940932382387295519252985978630636944169054356291683288985661566045428542768450646730817976966231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) - ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat))) = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((557387309044130750311928898264868312057940932382387295519252985978630636944169054356291683288985661566045428542768450646730817976966231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (215758585623021954606649628634567185308094684746883279899208444755161986083361144331402547864759591320065566831472018797875872113345878046307 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8759918822576589638378004706760178863758338533277808030997051619370957351924020330306984234856402374670813601849566385997330219921428610097760869858096319308283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) + ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat))) = N3.frac (8759918822576589638378004706760178863758338533277808030997051619370957351924020330306984234856402374670813601849566385997330219921428610097760869858096319308283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15590521077 : Int) * 1099511627776 - (62362084307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P01AtanUp - q11EdgeS001G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8759918822576589638378004706760178863758338533277808030997051619370957351924020330306984234856402374670813601849566385997330219921428610097760869858096319308283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) + ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P01AtanUp - q11EdgeS001G025082P01AtanDown)) = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P01AtanSeries.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c605c90c88c2eab
  have hBridge52 : q11EdgeS001G025082P01AtanSeries.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbc202f7d4f3479c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) - ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat))) = q11EdgeS001G025082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanH0) + ((q11EdgeS001G025082P01AtanDown * q11EdgeS001G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P01AtanUp - q11EdgeS001G025082P01AtanDown)) = q11EdgeS001G025082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a8e167f16bb2f98 : q11EdgeS001G025082P01AtanShifted.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a588df791fde8788 : q11EdgeS001G025082P01AtanShifted.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanShifted_exact : atanS q11EdgeS001G025082P01AtanReduced = q11EdgeS001G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P01AtanReduced q11EdgeS001G025082P01AtanRatio q11EdgeS001G025082P01AtanIndex q11EdgeS001G025082P01AtanSeries q11EdgeS001G025082P01AtanShifted
    q11EdgeS001G025082P01AtanIndex_exact q11EdgeS001G025082P01AtanRatio_exact q11EdgeS001G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01AtanSeries.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c605c90c88c2eab
  have hBridge5 : q11EdgeS001G025082P01AtanSeries.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbc202f7d4f3479c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P01AtanSeries.lo) = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P01AtanSeries.hi) = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P01AtanShifted.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8e167f16bb2f98
  have hBridge17 : q11EdgeS001G025082P01AtanShifted.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a588df791fde8788
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P01AtanSeries.lo) = q11EdgeS001G025082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P01AtanSeries.hi) = q11EdgeS001G025082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ecd5fa042de43fbc : q11EdgeS001G025082P01AtanPositive.lo = N3.frac (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c24bfc4da587c8e : q11EdgeS001G025082P01AtanPositive.hi = N3.frac (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P01AtanPositive_exact : atanP q11EdgeS001G025082P01AtanMagnitude = q11EdgeS001G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P01AtanMagnitude q11EdgeS001G025082P01AtanReduced q11EdgeS001G025082P01AtanShifted q11EdgeS001G025082P01AtanPositive
    q11EdgeS001G025082P01AtanReduced_exact q11EdgeS001G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01AtanMagnitude = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (71963504762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71963504762499999999 rfl
  have hInt7 : (1 : Int) * 71963504762500000000 < (1268795152389619639727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196831647627119639726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P01AtanShifted.lo = N3.frac (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a8e167f16bb2f98
  have hBridge24 : q11EdgeS001G025082P01AtanShifted.hi = N3.frac (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a588df791fde8788
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8759918822717208801826988576822762910974371709520253634333395244861408077170345200282120577214721563083308597690460790109693981249754064162234410669718160286203 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P01AtanShifted.hi) = N3.frac (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8759918822576588143171006339218033439676412095727213845900886323469827650409498177034420677163672158051156899065598537942952077820338340817967124371161458400773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P01AtanShifted.lo) = N3.frac (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P01AtanPositive.lo = N3.frac (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5fa042de43fbc
  have hBridge46 : q11EdgeS001G025082P01AtanPositive.hi = N3.frac (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c24bfc4da587c8e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P01AtanShifted.hi) = q11EdgeS001G025082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P01AtanShifted.lo) = q11EdgeS001G025082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P01AtanValue_exact : atanI q11EdgeS001G025082P01AtanArgument = q11EdgeS001G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P01AtanArgument q11EdgeS001G025082P01AtanMagnitude q11EdgeS001G025082P01AtanPositive q11EdgeS001G025082P01AtanValue
    q11EdgeS001G025082P01AtanMagnitude_exact q11EdgeS001G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01AtanArgument = N3.frac (1268795152389619639727) (71963504762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (71963504762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71963504762499999999 rfl
  have hInt7 : (0 : Int) * 71963504762500000000 ≤ (1268795152389619639727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268795152389619639727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P01AtanPositive.lo = N3.frac (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5fa042de43fbc
  have hBridge10 : q11EdgeS001G025082P01AtanPositive.hi = N3.frac (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c24bfc4da587c8e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664813484577 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2079980474310658156866926161899530763490379490346813446544593302800397046409463629201106202779296426737797755210642513405531976319478690312329811742067144640112748749737951232 rfl
  have hInt13 : (4465192403791517858249785746431410171752128557462588969980316108033547477216595306407453447817589745171387248941131349051157209721551634837603722331862702873531063688860843057 : Int) * 1099511627776 < ((1664813484577 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 869017124342976053827956435972453312741593328933383622300903890717409890771507677293231823397110628439436058519876354566671850102709460289413858763201693759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P01AtanPositive.lo) = N3.frac (1664813484577) 1099511627776 := root129_rdn_cert (1664813484577 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664813484579 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2080011847286414311760242251038189253408620681597586408353839639748111455672113636333125484704454378749816252865449801600344477992052127224073244320442345145878453218101428223 rfl
  have hInt17 : (4465192403794199984474857544071374995624243862743838839939427573566402862180132160952002090582471221520298600071785689856957126643090729027628530951784860016871622556523905999 : Int) * 1099511627776 ≤ (1664813484579 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 868985751367219898934640346833794822823352137682610660491657553769695481508857670161212541471952676427417560865069066371859348430136023377670426184826493254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G025082P01AtanPositive.hi) = N3.frac (1664813484579) 1099511627776 := root129_rup_cert (1664813484579 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P01AtanValue.lo = N3.frac (1664813484577) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082P01AtanValue.hi = N3.frac (1664813484579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664813484577 : Int) * 1099511627776 = (1664813484577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P01AtanPositive.lo) = q11EdgeS001G025082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664813484579 : Int) * 1099511627776 = (1664813484579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P01AtanPositive.hi) = q11EdgeS001G025082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P01 : EV := ⟨⟨((-460807452353 : Rat) / 1099511627776), ((-230403726175 : Rat) / 549755813888)⟩, ⟨((1555044479961 : Rat) / 2199023255552), ((1555044479963 : Rat) / 2199023255552)⟩, ⟨((1664813484577 : Rat) / 1099511627776), ((1664813484579 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082P01AtU_exact : edge q11EdgeS001G025082P01U q11EdgeS001G025082Y = q11EdgeS001G025082P01 := by
  refine q11Edge082_exact q11EdgeS001G025082P01U q11EdgeS001G025082Y q11EdgeS001G025082P01LogArgument q11EdgeS001G025082P01AtanArgument q11EdgeS001G025082P01LogValue q11EdgeS001G025082P01AtanValue q11EdgeS001G025082P01
    q11EdgeS001G025082P01LogArgument_exact q11EdgeS001G025082P01AtanArgument_exact q11EdgeS001G025082P01LogValue_exact q11EdgeS001G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P01U = N3.frac (1268795152389619639727) (626580060187319802500) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (626580060187319802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626580060187319802499 rfl
  have hInt18 : (0 : Int) * 626580060187319802500 ≤ (1268795152389619639727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268795152389619639727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P01LogValue.lo = N3.frac (1555044479961) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082P01LogValue.hi = N3.frac (1555044479963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555044479961 : Int) * (2199023255552 : Int) = (1555044479961 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) = N3.frac (1555044479961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555044479963 : Int) * (2199023255552 : Int) = (1555044479963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) = N3.frac (1555044479963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P01AtanValue.lo = N3.frac (1664813484577) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082P01AtanValue.hi = N3.frac (1664813484579) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555044479961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643978775591 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643978775591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268795152389619639727 : Int) * (-643978775591 : Int) * (1377864123817088095042907668480000 : Int) = (-817077148711663513369600001503657 : Int) * 626580060187319802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (-817077148711663513369600001503657) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1664813484577 : Int) * (4305825386928400297009086464 : Int) = (748786332037694748737265625 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.lo) = N3.frac (748786332037694748737265625) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-817077148711663513369600001503657 : Int) * 4305825386928400297009086464 + (748786332037694748737265625 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (-577465522459601193773675001503657 : Int) * 1377864123817088095042907668480000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.lo)) = N3.frac (-577465522459601193773675001503657) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555044479963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643978775589 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643978775589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268795152389619639727 : Int) * (-643978775589 : Int) * (1377864123817088095042907668480000 : Int) = (-817077148709125923064820762224203 : Int) * 626580060187319802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (-817077148709125923064820762224203) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1664813484579 : Int) * (4305825386928400297009086464 : Int) = (748786332038594292546796875 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.hi) = N3.frac (748786332038594292546796875) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-817077148709125923064820762224203 : Int) * 4305825386928400297009086464 + (748786332038594292546796875 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (-577465522456775749449845762224203 : Int) * 1377864123817088095042907668480000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.hi)) = N3.frac (-577465522456775749449845762224203) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-460807452353 : Int) * 1377864123817088095042907668480000 ≤ (-577465522459601193773675001503657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676519077802013892790764246663168 rfl
  have hInt80 : (-577465522459601193773675001503657 : Int) * 1099511627776 < ((-460807452353 : Int)+1) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701345046015074202252143421816831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.lo))) = N3.frac (-460807452353) 1099511627776 := root129_rdn_cert (-460807452353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-460807452350 : Int)-1) * 1377864123817088095042907668480000 < (-577465522456775749449845762224203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027399717851784248321213802217471 rfl
  have hInt84 : (-577465522456775749449845762224203 : Int) * 1099511627776 ≤ (-460807452350 : Int) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350464405965303846721693866262528 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.hi))) = N3.frac (-460807452350) 1099511627776 := root129_rup_cert (-460807452350 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P01.g.lo = N3.frac (-460807452353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-460807452353 : Int) * 1099511627776 = (-460807452353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.lo))) = q11EdgeS001G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P01.g.hi = N3.frac (-230403726175) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-460807452350 : Int) * 549755813888 = (-230403726175 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P01AtanValue.hi))) = q11EdgeS001G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P01.l.lo = N3.frac (1555044479961) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555044479961 : Int) * 2199023255552 = (1555044479961 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.lo) = q11EdgeS001G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P01.l.hi = N3.frac (1555044479963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555044479963 : Int) * 2199023255552 = (1555044479963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P01LogValue.hi) = q11EdgeS001G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P01.a.lo = N3.frac (1664813484577) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664813484577 : Int) * 1099511627776 = (1664813484577 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082P01AtanValue.lo = q11EdgeS001G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P01.a.hi = N3.frac (1664813484579) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664813484579 : Int) * 1099511627776 = (1664813484579 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082P01AtanValue.hi = q11EdgeS001G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P01_exact : edge (q11EdgeS001G025082X - pinnedEdge 1) q11EdgeS001G025082Y = q11EdgeS001G025082P01 := by
  rw [q11EdgeS001G025082P01U_exact]
  exact q11EdgeS001G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
