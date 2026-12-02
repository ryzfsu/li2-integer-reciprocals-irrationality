/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082F03U : Rat := ((1184169397609572668589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082F03LogArgument : Rat := ((1403161830573686787253112779956714827250921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082F03AtanArgument : Rat := ((394723132536524222863 : Rat) / 10025901670000000000)
theorem q11EdgeS002G005082F03U_exact : q11EdgeS002G005082X + frequencyEdge 3 = q11EdgeS002G005082F03U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 2 + (7 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (1184169397609572668589 : Int) * 200862558245140805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G005082X + frequencyEdge 3) = N3.frac (1184169397609572668589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082F03U = N3.frac (1184169397609572668589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1184169397609572668589 : Int) * 200862558245140805000 = (1184169397609572668589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X + frequencyEdge 3) = q11EdgeS002G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082F03LogArgument_exact : q11EdgeS002G005082F03U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082F03LogArgument := by
  have hBridge1 : q11EdgeS002G005082F03U = N3.frac (1184169397609572668589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184169397609572668589 : Int) * (1184169397609572668589 : Int) * (40345767304782582385052394276048025000000 : Int) = (1402257162235018208153012779956714827250921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082F03U * q11EdgeS002G005082F03U) = N3.frac (1402257162235018208153012779956714827250921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03U ^ 2) = (q11EdgeS002G005082F03U * q11EdgeS002G005082F03U) := pow_two q11EdgeS002G005082F03U
  have hBridge8 : (q11EdgeS002G005082F03U ^ 2) = N3.frac (1402257162235018208153012779956714827250921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1402257162235018208153012779956714827250921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082F03U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082F03LogArgument = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 = (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082F03U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082F03AtanArgument_exact : q11EdgeS002G005082F03U / q11EdgeS002G005082Y = q11EdgeS002G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G005082F03U = N3.frac (1184169397609572668589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1184169397609572668589 : Int) * 40172511649028161 * (10025901670000000000 : Int) = (394723132536524222863 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082F03U / q11EdgeS002G005082Y) = N3.frac (394723132536524222863) (10025901670000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082F03AtanArgument = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hInt10 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394723132536524222863 : Int) * 10025901670000000000 = (394723132536524222863 : Int) * 10025901670000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082F03U / q11EdgeS002G005082Y) = q11EdgeS002G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082F03LogK : Int := 5
def q11EdgeS002G005082F03LogDown : Rat := ((1194977233231 : Rat) / 1099511627776)
def q11EdgeS002G005082F03LogUp : Rat := ((74686077077 : Rat) / 68719476736)
def q11EdgeS002G005082F03LogY : Rat := ((95465605455 : Rat) / 2294488861007)
theorem q11EdgeS002G005082F03LogK_exact : logRed q11EdgeS002G005082F03LogArgument = q11EdgeS002G005082F03LogK := by
  have hBridge1 : q11EdgeS002G005082F03LogArgument = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13830584257845826097276062738818668667481 : Int) * 1403161830573686787253112779956714827250921 + (-481005796185269595933274389266083604292860 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082F03LogArgument.num = (1403161830573686787253112779956714827250921 : Int) ∧ q11EdgeS002G005082F03LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (13830584257845826097276062738818668667481) (-481005796185269595933274389266083604292860) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1403161830573686787253112779956714827250921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1403161830573686787253112779956714827250921 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1403161830573686787253112779956714827250921 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2582129107506085272643353233667073600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1403161830573686787253112779956714827250921 : Int) * 1 * (2582129107506085272643353233667073600000000 : Int) = (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082F03LogArgument / pow2z (6 : Int)) = N3.frac (1403161830573686787253112779956714827250921) (2582129107506085272643353233667073600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2582129107506085272643353233667073600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582129107506085272643353233667073599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1403161830573686787253112779956714827250921 : Int) * 3 ≤ (4 : Int) * 2582129107506085272643353233667073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6119030938303280728814074594798149918247237 rfl
  have hBridge42 : (q11EdgeS002G005082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2582129107506085272643353233667073600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582129107506085272643353233667073599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1403161830573686787253112779956714827250921 : Int) * 3 < (2 : Int) * 2582129107506085272643353233667073600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954772723291110183527368127464002718247236 rfl
  have hBridge46 : (q11EdgeS002G005082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1403161830573686787253112779956714827250921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G005082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS002G005082F03LogDown_exact : rdn (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK) = q11EdgeS002G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogArgument = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1291064553753042636321676616833536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1403161830573686787253112779956714827250921 : Int) * 1 * (1291064553753042636321676616833536800000000 : Int) = (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK) = N3.frac (1403161830573686787253112779956714827250921) (1291064553753042636321676616833536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1291064553753042636321676616833536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194977233231 : Int) * 1291064553753042636321676616833536800000000 ≤ (1403161830573686787253112779956714827250921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799716566598569918267701175873391105181696 rfl
  have hInt18 : (1403161830573686787253112779956714827250921 : Int) * 1099511627776 < ((1194977233231 : Int)+1) * 1291064553753042636321676616833536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491347987154472718053975440960145694818303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK)) = N3.frac (1194977233231) 1099511627776 := root129_rdn_cert (1194977233231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F03LogDown = N3.frac (1194977233231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194977233231 : Int) * 1099511627776 = (1194977233231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK)) = q11EdgeS002G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F03LogUp_exact : rup (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK) = q11EdgeS002G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogArgument = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1291064553753042636321676616833536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1403161830573686787253112779956714827250921 : Int) * 1 * (1291064553753042636321676616833536800000000 : Int) = (1403161830573686787253112779956714827250921 : Int) * 40345767304782582385052394276048025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK) = N3.frac (1403161830573686787253112779956714827250921) (1291064553753042636321676616833536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1291064553753042636321676616833536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194977233232 : Int)-1) * 1291064553753042636321676616833536800000000 < (1403161830573686787253112779956714827250921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799716566598569918267701175873391105181695 rfl
  have hInt18 : (1403161830573686787253112779956714827250921 : Int) * 1099511627776 ≤ (1194977233232 : Int) * 1291064553753042636321676616833536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491347987154472718053975440960145694818304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK)) = N3.frac (1194977233232) 1099511627776 := root129_rup_cert (1194977233232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F03LogUp = N3.frac (74686077077) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194977233232 : Int) * 68719476736 = (74686077077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082F03LogArgument / pow2z q11EdgeS002G005082F03LogK)) = q11EdgeS002G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F03LogY_exact : logCoordinate q11EdgeS002G005082F03LogDown = q11EdgeS002G005082F03LogY := by
  have hBridge1 : q11EdgeS002G005082F03LogDown = N3.frac (1194977233231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1194977233231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95465605455 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082F03LogDown - (1 : Rat)) = N3.frac (95465605455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1194977233231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294488861007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082F03LogDown + (1 : Rat)) = N3.frac (2294488861007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95465605455 : Int) * 1099511627776 * (2294488861007 : Int) = (95465605455 : Int) * 1099511627776 * (2294488861007 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082F03LogDown - (1 : Rat)) / (q11EdgeS002G005082F03LogDown + (1 : Rat))) = N3.frac (95465605455) (2294488861007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082F03LogDown = ((q11EdgeS002G005082F03LogDown - (1 : Rat)) / (q11EdgeS002G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082F03LogDown = N3.frac (95465605455) (2294488861007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt23 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95465605455 : Int) * 2294488861007 = (95465605455 : Int) * 2294488861007 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082F03LogDown = q11EdgeS002G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082F03LogH0 : Rat := ((4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924 : Rat) / 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249)
def q11EdgeS002G005082F03LogH1 : Rat := ((769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961 : Rat) / 2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403)
def q11EdgeS002G005082F03LogH2 : Rat := ((146100976406743702747000746612631760901439777445618866108484032796096365024 : Rat) / 729601513792802449729098798906760534845202541618206081776933846107680398245)
def q11EdgeS002G005082F03LogH3 : Rat := ((3964888212133715265210162514783210407441261004243 : Rat) / 27716846376448606404457754309065890792439091294401)
def q11EdgeS002G005082F03LogH4 : Rat := ((5272135782051019031582524 : Rat) / 47382112199566801485486441)
def q11EdgeS002G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F03LogP1 : Rat := ((9113681824889725757025 : Rat) / 5264679133285200165054049)
def q11EdgeS002G005082F03LogP2 : Rat := ((83059196405325321897078377549913709336850625 : Rat) / 27716846376448606404457754309065890792439091294401)
def q11EdgeS002G005082F03LogP3 : Rat := ((756975088669159429379968638946338094153030374228695233057469390625 : Rat) / 145920302758560489945819759781352106969040508323641216355386769221536079649)
def q11EdgeS002G005082F03LogP4 : Rat := ((6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625 : Rat) / 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801)
def q11EdgeS002G005082F03LogP5 : Rat := ((62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625 : Rat) / 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249)
def q11EdgeS002G005082F03LogP6 : Rat := ((573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625 : Rat) / 21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201)
theorem q11EdgeS002G005082F03LogH6_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 6 0 = q11EdgeS002G005082F03LogH6 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082F03LogH5_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 5 1 = q11EdgeS002G005082F03LogH5 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5264679133285200165054049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH6)) = q11EdgeS002G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 5 0 q11EdgeS002G005082F03LogH6 q11EdgeS002G005082F03LogH5 q11EdgeS002G005082F03LogH6_exact hBridge32
theorem q11EdgeS002G005082F03LogH4_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 4 2 = q11EdgeS002G005082F03LogH4 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH4 = N3.frac (5272135782051019031582524) (47382112199566801485486441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (1 : Int) * (5264679133285200165054049 : Int) = (828516529535429614275 : Int) * 5264679133285200165054049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH5) = N3.frac (828516529535429614275) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47382112199566801485486441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5264679133285200165054049 + (828516529535429614275 : Int) * 9) * (47382112199566801485486441 : Int) = (5272135782051019031582524 : Int) * 9 * 5264679133285200165054049 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH5)) = N3.frac (5272135782051019031582524) (47382112199566801485486441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47382112199566801485486441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47382112199566801485486441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5272135782051019031582524 : Int) * 47382112199566801485486441 = (5272135782051019031582524 : Int) * 47382112199566801485486441 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH5)) = q11EdgeS002G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 4 1 q11EdgeS002G005082F03LogH5 q11EdgeS002G005082F03LogH4 q11EdgeS002G005082F03LogH5_exact hBridge32
theorem q11EdgeS002G005082F03LogH3_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 3 3 = q11EdgeS002G005082F03LogH3 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH3 = N3.frac (3964888212133715265210162514783210407441261004243) (27716846376448606404457754309065890792439091294401) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH4 = N3.frac (5272135782051019031582524) (47382112199566801485486441) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47382112199566801485486441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (5272135782051019031582524 : Int) * (27716846376448606404457754309065890792439091294401 : Int) = (5338729783914350287626184916654579949962247900 : Int) * 5264679133285200165054049 * 47382112199566801485486441 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH4) = N3.frac (5338729783914350287626184916654579949962247900) (27716846376448606404457754309065890792439091294401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27716846376448606404457754309065890792439091294401 + (5338729783914350287626184916654579949962247900 : Int) * 7) * (27716846376448606404457754309065890792439091294401 : Int) = (3964888212133715265210162514783210407441261004243 : Int) * 7 * 27716846376448606404457754309065890792439091294401 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH4)) = N3.frac (3964888212133715265210162514783210407441261004243) (27716846376448606404457754309065890792439091294401) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3964888212133715265210162514783210407441261004243 : Int) * 27716846376448606404457754309065890792439091294401 = (3964888212133715265210162514783210407441261004243 : Int) * 27716846376448606404457754309065890792439091294401 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH4)) = q11EdgeS002G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 3 2 q11EdgeS002G005082F03LogH4 q11EdgeS002G005082F03LogH3 q11EdgeS002G005082F03LogH4_exact hBridge32
theorem q11EdgeS002G005082F03LogH2_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 2 4 = q11EdgeS002G005082F03LogH2 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH2 = N3.frac (146100976406743702747000746612631760901439777445618866108484032796096365024) (729601513792802449729098798906760534845202541618206081776933846107680398245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH3 = N3.frac (3964888212133715265210162514783210407441261004243) (27716846376448606404457754309065890792439091294401) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (3964888212133715265210162514783210407441261004243 : Int) * (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) = (36134729636642560236197366255930786479853824395529950619452714912057075 : Int) * 5264679133285200165054049 * 27716846376448606404457754309065890792439091294401 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH3) = N3.frac (36134729636642560236197366255930786479853824395529950619452714912057075) (145920302758560489945819759781352106969040508323641216355386769221536079649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (729601513792802449729098798906760534845202541618206081776933846107680398245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145920302758560489945819759781352106969040508323641216355386769221536079649 + (36134729636642560236197366255930786479853824395529950619452714912057075 : Int) * 5) * (729601513792802449729098798906760534845202541618206081776933846107680398245 : Int) = (146100976406743702747000746612631760901439777445618866108484032796096365024 : Int) * 5 * 145920302758560489945819759781352106969040508323641216355386769221536079649 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH3)) = N3.frac (146100976406743702747000746612631760901439777445618866108484032796096365024) (729601513792802449729098798906760534845202541618206081776933846107680398245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (729601513792802449729098798906760534845202541618206081776933846107680398245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (729601513792802449729098798906760534845202541618206081776933846107680398245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146100976406743702747000746612631760901439777445618866108484032796096365024 : Int) * 729601513792802449729098798906760534845202541618206081776933846107680398245 = (146100976406743702747000746612631760901439777445618866108484032796096365024 : Int) * 729601513792802449729098798906760534845202541618206081776933846107680398245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH3)) = q11EdgeS002G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 2 3 q11EdgeS002G005082F03LogH3 q11EdgeS002G005082F03LogH2 q11EdgeS002G005082F03LogH3_exact hBridge32
theorem q11EdgeS002G005082F03LogH1_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 1 5 = q11EdgeS002G005082F03LogH1 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH1 = N3.frac (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961) (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH2 = N3.frac (146100976406743702747000746612631760901439777445618866108484032796096365024) (729601513792802449729098798906760534845202541618206081776933846107680398245) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (729601513792802449729098798906760534845202541618206081776933846107680398245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (146100976406743702747000746612631760901439777445618866108484032796096365024 : Int) * (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) = (266303562655356543317476256031939691892145910606466822176926261661199282385265977922365826458720 : Int) * 5264679133285200165054049 * 729601513792802449729098798906760534845202541618206081776933846107680398245 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH2) = N3.frac (266303562655356543317476256031939691892145910606466822176926261661199282385265977922365826458720) (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 + (266303562655356543317476256031939691892145910606466822176926261661199282385265977922365826458720 : Int) * 3) * (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 : Int) = (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961 : Int) * 3 * 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH2)) = N3.frac (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961) (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961 : Int) * 2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 = (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961 : Int) * 2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH2)) = q11EdgeS002G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 1 4 q11EdgeS002G005082F03LogH2 q11EdgeS002G005082F03LogH1 q11EdgeS002G005082F03LogH2_exact hBridge32
theorem q11EdgeS002G005082F03LogH0_exact : hsum (q11EdgeS002G005082F03LogY ^ 2) 0 6 = q11EdgeS002G005082F03LogH0 := by
  have hBridge1 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt2 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge6 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge8 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F03LogH0 = N3.frac (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F03LogH1 = N3.frac (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961) (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403) := rfl
  have hInt19 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9113681824889725757025 : Int) * (769022483743618312597444272006878971632151475962096425686629833589632739905463373209769843133324961 : Int) * (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) = (2336208744341922934343638216610139695241106976511166859831817455584021320207742261807907095083329161186340637643684533675 : Int) * 5264679133285200165054049 * 2304670719166956728902475529716349457669425114690831075660297164413947426174922725828008236961846403 := rfl
  have hBridge23 : ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH1) = N3.frac (2336208744341922934343638216610139695241106976511166859831817455584021320207742261807907095083329161186340637643684533675) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 + (2336208744341922934343638216610139695241106976511166859831817455584021320207742261807907095083329161186340637643684533675 : Int) * 1) * (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) = (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924 : Int) * 1 * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH1)) = N3.frac (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 = (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F03LogY ^ 2) * q11EdgeS002G005082F03LogH1)) = q11EdgeS002G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 0 5 q11EdgeS002G005082F03LogH1 q11EdgeS002G005082F03LogH0 q11EdgeS002G005082F03LogH1_exact hBridge32
theorem q11EdgeS002G005082F03LogP0_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F03LogP0 := by
  have hBridge1 : q11EdgeS002G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082F03LogP1_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F03LogP1 := by
  have hBridge1 : q11EdgeS002G005082F03LogP1 = N3.frac (9113681824889725757025) (5264679133285200165054049) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9113681824889725757025 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 1 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP0 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9113681824889725757025 : Int) * 5264679133285200165054049 = (9113681824889725757025 : Int) * 5264679133285200165054049 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP0 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 0 q11EdgeS002G005082F03LogP0 q11EdgeS002G005082F03LogP1 q11EdgeS002G005082F03LogP0_exact hBridge19
theorem q11EdgeS002G005082F03LogP2_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F03LogP2 := by
  have hBridge1 : q11EdgeS002G005082F03LogP2 = N3.frac (83059196405325321897078377549913709336850625) (27716846376448606404457754309065890792439091294401) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP1 = N3.frac (9113681824889725757025) (5264679133285200165054049) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9113681824889725757025 : Int) * (9113681824889725757025 : Int) * (27716846376448606404457754309065890792439091294401 : Int) = (83059196405325321897078377549913709336850625 : Int) * 5264679133285200165054049 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP1 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (83059196405325321897078377549913709336850625) (27716846376448606404457754309065890792439091294401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83059196405325321897078377549913709336850625 : Int) * 27716846376448606404457754309065890792439091294401 = (83059196405325321897078377549913709336850625 : Int) * 27716846376448606404457754309065890792439091294401 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP1 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 1 q11EdgeS002G005082F03LogP1 q11EdgeS002G005082F03LogP2 q11EdgeS002G005082F03LogP1_exact hBridge19
theorem q11EdgeS002G005082F03LogP3_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F03LogP3 := by
  have hBridge1 : q11EdgeS002G005082F03LogP3 = N3.frac (756975088669159429379968638946338094153030374228695233057469390625) (145920302758560489945819759781352106969040508323641216355386769221536079649) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP2 = N3.frac (83059196405325321897078377549913709336850625) (27716846376448606404457754309065890792439091294401) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (27716846376448606404457754309065890792439091294401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83059196405325321897078377549913709336850625 : Int) * (9113681824889725757025 : Int) * (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) = (756975088669159429379968638946338094153030374228695233057469390625 : Int) * 27716846376448606404457754309065890792439091294401 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP2 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (756975088669159429379968638946338094153030374228695233057469390625) (145920302758560489945819759781352106969040508323641216355386769221536079649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (756975088669159429379968638946338094153030374228695233057469390625 : Int) * 145920302758560489945819759781352106969040508323641216355386769221536079649 = (756975088669159429379968638946338094153030374228695233057469390625 : Int) * 145920302758560489945819759781352106969040508323641216355386769221536079649 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP2 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 2 q11EdgeS002G005082F03LogP2 q11EdgeS002G005082F03LogP3 q11EdgeS002G005082F03LogP2_exact hBridge19
theorem q11EdgeS002G005082F03LogP4_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F03LogP4 := by
  have hBridge1 : q11EdgeS002G005082F03LogP4 = N3.frac (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625) (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP3 = N3.frac (756975088669159429379968638946338094153030374228695233057469390625) (145920302758560489945819759781352106969040508323641216355386769221536079649) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (145920302758560489945819759781352106969040508323641216355386769221536079649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (756975088669159429379968638946338094153030374228695233057469390625 : Int) * (9113681824889725757025 : Int) * (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) = (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625 : Int) * 145920302758560489945819759781352106969040508323641216355386769221536079649 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP3 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625) (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625 : Int) * 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 = (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625 : Int) * 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP3 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 3 q11EdgeS002G005082F03LogP3 q11EdgeS002G005082F03LogP4 q11EdgeS002G005082F03LogP3_exact hBridge19
theorem q11EdgeS002G005082F03LogP5_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F03LogP5 := by
  have hBridge1 : q11EdgeS002G005082F03LogP5 = N3.frac (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP4 = N3.frac (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625) (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6898830107498406874713666147530769623698563155299878440659747649485484258904593562890625 : Int) * (9113681824889725757025 : Int) * (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) = (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625 : Int) * 768223573055652242967491843238783152556475038230277025220099054804649142058307575276002745653948801 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP4 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 = (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP4 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 4 q11EdgeS002G005082F03LogP4 q11EdgeS002G005082F03LogP5 q11EdgeS002G005082F03LogP4_exact hBridge19
theorem q11EdgeS002G005082F03LogP6_exact : (q11EdgeS002G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F03LogP6 := by
  have hBridge1 : q11EdgeS002G005082F03LogP6 = N3.frac (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625) (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201) := rfl
  have hBridge2 : q11EdgeS002G005082F03LogP5 = N3.frac (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := rfl
  have hBridge3 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hInt4 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge8 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge10 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge9.trans hBridge8
  have hInt11 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62873742563710263683015466558741358543457844021298669897804161708049051360100841338226300567492803275400390625 : Int) * (9113681824889725757025 : Int) * (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 : Int) = (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625 : Int) * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 * 5264679133285200165054049 := rfl
  have hBridge15 : (q11EdgeS002G005082F03LogP5 * (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625) (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625 : Int) * 21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 = (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625 : Int) * 21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 := rfl
  have hBridge19 : (q11EdgeS002G005082F03LogP5 * (q11EdgeS002G005082F03LogY ^ 2)) = q11EdgeS002G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03LogY ^ 2) 5 q11EdgeS002G005082F03LogP5 q11EdgeS002G005082F03LogP6 q11EdgeS002G005082F03LogP5_exact hBridge19
def q11EdgeS002G005082F03LogPositive : QI := ⟨((3902163391303 : Rat) / 1099511627776), ((3902163391305 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082F03LogPositive_exact : logPos q11EdgeS002G005082F03LogArgument q11EdgeS002G005082F03LogK = q11EdgeS002G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082F03LogArgument q11EdgeS002G005082F03LogK q11EdgeS002G005082F03LogDown q11EdgeS002G005082F03LogUp q11EdgeS002G005082F03LogY q11EdgeS002G005082F03LogH0 q11EdgeS002G005082F03LogP6 q11EdgeS002G005082F03LogPositive
    q11EdgeS002G005082F03LogDown_exact q11EdgeS002G005082F03LogUp_exact q11EdgeS002G005082F03LogY_exact q11EdgeS002G005082F03LogH0_exact q11EdgeS002G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03LogDown = N3.frac (1194977233231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082F03LogUp = N3.frac (74686077077) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G005082F03LogY = N3.frac (95465605455) (2294488861007) := rfl
  have hBridge7 : q11EdgeS002G005082F03LogH0 = N3.frac (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924) (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249) := rfl
  have hBridge8 : q11EdgeS002G005082F03LogP6 = N3.frac (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625) (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1194977233231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194977233230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294488861007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294488861006 rfl
  have hInt15 : (0 : Int) * 2294488861007 ≤ (95465605455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95465605455 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G005082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95465605455 : Int) * (4046786823508232824023827232440572650679275900926367713679583278408433405583683415008480519358709390573307776984246128278924 : Int) * (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) = (386328954253529673722539136091256285404011290902926289160385503545354923842093914882826626740152040298474896491861170632887076775930420 : Int) * 2294488861007 * 4044450614763890901089483594223962510984034793949856546819751460952849384263475672746672612263626061412121436346602443745249 := rfl
  have hBridge21 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0) = N3.frac (386328954253529673722539136091256285404011290902926289160385503545354923842093914882826626740152040298474896491861170632887076775930420) (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (386328954253529673722539136091256285404011290902926289160385503545354923842093914882826626740152040298474896491861170632887076775930420 : Int) * (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) = (772657908507059347445078272182512570808022581805852578320771007090709847684187829765653253480304080596949792983722341265774153551860840 : Int) * 1 * 9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) = N3.frac (772657908507059347445078272182512570808022581805852578320771007090709847684187829765653253480304080596949792983722341265774153551860840) (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48855942720657163594211499973813489960586034052400242797040617183809917499568490707221376972956525044440858950400609109903007618735306099432882723528832907803407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95465605455 : Int) * (573011284865681780329637433735414248293338594028391738356018055368652821041882975768499698820712855805001927862007512108808837890625 : Int) * (48855942720657163594211499973813489960586034052400242797040617183809917499568490707221376972956525044440858950400609109903007618735306099432882723528832907803407 : Int) = (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 2294488861007 * 21292734757149956131737982876566827700302383929724436395741799214182249588645623396687676318677805649286224323429219532671770543847762748248071963201 := rfl
  have hBridge31 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) = N3.frac (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375) (48855942720657163594211499973813489960586034052400242797040617183809917499568490707221376972956525044440858950400609109903007618735306099432882723528832907803407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294488861007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95465605455 : Int) * (95465605455 : Int) * (5264679133285200165054049 : Int) = (9113681824889725757025 : Int) * 2294488861007 * 2294488861007 := rfl
  have hBridge36 : (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) = N3.frac (9113681824889725757025) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G005082F03LogY ^ 2) = (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogY) := pow_two q11EdgeS002G005082F03LogY
  have hBridge38 : (q11EdgeS002G005082F03LogY ^ 2) = N3.frac (9113681824889725757025) (5264679133285200165054049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5264679133285200165054049 - (9113681824889725757025 : Int) * 1) * (5264679133285200165054049 : Int) = (5255565451460310439297024 : Int) * 1 * 5264679133285200165054049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2)) = N3.frac (5255565451460310439297024) (5264679133285200165054049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48855942720657163594211499973813489960586034052400242797040617183809917499568490707221376972956525044440858950400609109903007618735306099432882723528832907803407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5264679133285200165054049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48771368237400239523047592453834817421744916202292289824624314525515914577719620190344121692189546696149431220287797466629707004244695088422047177404762745208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5255565451460310439297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 5264679133285200165054049 * (48771368237400239523047592453834817421744916202292289824624314525515914577719620190344121692189546696149431220287797466629707004244695088422047177404762745208832 : Int) = (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 48855942720657163594211499973813489960586034052400242797040617183809917499568490707221376972956525044440858950400609109903007618735306099432882723528832907803407 * (5255565451460310439297024 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))) = N3.frac (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375) (48771368237400239523047592453834817421744916202292289824624314525515914577719620190344121692189546696149431220287797466629707004244695088422047177404762745208832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48771368237400239523047592453834817421744916202292289824624314525515914577719620190344121692189546696149431220287797466629707004244695088422047177404762745208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) = (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 1 * 48771368237400239523047592453834817421744916202292289824624314525515914577719620190344121692189546696149431220287797466629707004244695088422047177404762745208832 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2)))) = N3.frac (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375) (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G005082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74686077077 : Int) * 1099511627776 - (1194977233231 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194977233231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1194977233231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1194977233231 : Int) = (1 : Int) * 1099511627776 * (1194977233231 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) / q11EdgeS002G005082F03LogDown) = N3.frac (1) (1194977233231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((772657908507059347445078272182512570808022581805852578320771007090709847684187829765653253480304080596949792983722341265774153551860840 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 - (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743) * (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) = (2030377104873641243962212134105753357961380614253765548146012284252549357857807685084984861799510283572711949666327987192259047335860279000457759272487643710705 : Int) * 9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) = N3.frac (2030377104873641243962212134105753357961380614253765548146012284252549357857807685084984861799510283572711949666327987192259047335860279000457759272487643710705) (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2030377104873641243962212134105753357961380614253765548146012284252549357857807685084984861799510283572711949666327987192259047335860279000457759272487643710705 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) * (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Int) = (8253547484339309199498031520893569441857662849446147855252918214087037191529728166919002234218544027324570952844939266299018805836249008835702819400160182459670013978289072161 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogK : Rat) * L2.lo)) = N3.frac (8253547484339309199498031520893569441857662849446147855252918214087037191529728166919002234218544027324570952844939266299018805836249008835702819400160182459670013978289072161) (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((772657908507059347445078272182512570808022581805852578320771007090709847684187829765653253480304080596949792983722341265774153551860840 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 + (54702869242249789510531147092183763488557269322238864762077209998680154788457122194996917664904502274126620460788780835225679548083460693359375 : Int) * 9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743) * (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) = (2030377104873641353367950618605332379023674798621292525260550928730278882012227682445294438713754673566547279475332535445499968913421949451816855439409030429455 : Int) * 9279946884468660971872420107496752305894025721131264282783493697772527618629923565951565913361888701665259948506484692423279169277605743 * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) = N3.frac (2030377104873641353367950618605332379023674798621292525260550928730278882012227682445294438713754673566547279475332535445499968913421949451816855439409030429455) (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194977233231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2030377104873641353367950618605332379023674798621292525260550928730278882012227682445294438713754673566547279475332535445499968913421949451816855439409030429455 : Int) * 1194977233231 + (1 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) * (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) = (2030377104894048172377184533081417432589663332678266568659740225993735138667871900899961847119638411022100652345191961861205054761937842198633042120428822264591 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 * 1194977233231 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) / q11EdgeS002G005082F03LogDown)) = N3.frac (2030377104894048172377184533081417432589663332678266568659740225993735138667871900899961847119638411022100652345191961861205054761937842198633042120428822264591) (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2030377104894048172377184533081417432589663332678266568659740225993735138667871900899961847119638411022100652345191961861205054761937842198633042120428822264591 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416) * (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Int) = (8253547484341255355860269529351627291115694856621506442905896179656239281351698629921089519428621997631468021527546711196605588814001413703328013030240683660817200061463959519 : Int) * 24385684118700119761523796226917408710872458101146144912312157262757957288859810095172060846094773348074715610143898733314853502122347544211023588702381372604416 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) / q11EdgeS002G005082F03LogDown)) + ((q11EdgeS002G005082F03LogK : Rat) * L2.hi)) = N3.frac (8253547484341255355860269529351627291115694856621506442905896179656239281351698629921089519428621997631468021527546711196605588814001413703328013030240683660817200061463959519) (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902163391303 : Int) * 2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 ≤ (8253547484339309199498031520893569441857662849446147855252918214087037191529728166919002234218544027324570952844939266299018805836249008835702819400160182459670013978289072161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1407935981778394485576172209951580771338665650594858401675044481112446864176788713607174186126150229300346392537873397630557022112362287554930479591477296285291255213835943936 rfl
  have hInt114 : (8253547484339309199498031520893569441857662849446147855252918214087037191529728166919002234218544027324570952844939266299018805836249008835702819400160182459670013978289072161 : Int) * 1099511627776 < ((3902163391303 : Int)+1) * 2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917664081421613884014949103803207504463227402569256065212635311554747243723812682493066601961196166962272207367512452638269796556227070222762657453656425314708744786164056063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogK : Rat) * L2.lo))) = N3.frac (3902163391303) 1099511627776 := root129_rdn_cert (3902163391303 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902163391305 : Int)-1) * 2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 < (8253547484341255355860269529351627291115694856621506442905896179656239281351698629921089519428621997631468021527546711196605588814001413703328013030240683660817200061463959519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222157468329317494040692557469198547223805184256922271641636842100958579493561964472532650053394099934311431994356913453525273344935381454235616137609343558885380293859999743 rfl
  have hInt118 : (8253547484341255355860269529351627291115694856621506442905896179656239281351698629921089519428621997631468021527546711196605588814001413703328013030240683660817200061463959519 : Int) * 1099511627776 ≤ (3902163391305 : Int) * 2325600063200008369591121313754788275801893053164114466887679792667194107900601396100240788087346396262618599905385850268826818668589357777693137045133721600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1103442594870690875550428756285589728578087868907192195246042950566235528407039431627708138033952296328307167911028936815301545323653976323457520907524378041114619706140000256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) / q11EdgeS002G005082F03LogDown)) + ((q11EdgeS002G005082F03LogK : Rat) * L2.hi))) = N3.frac (3902163391305) 1099511627776 := root129_rup_cert (3902163391305 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G005082F03LogPositive.lo = N3.frac (3902163391303) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G005082F03LogPositive.hi = N3.frac (3902163391305) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902163391303 : Int) * 1099511627776 = (3902163391303 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogK : Rat) * L2.lo))) = q11EdgeS002G005082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902163391305 : Int) * 1099511627776 = (3902163391305 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F03LogY * q11EdgeS002G005082F03LogP6) / ((1 : Rat) - (q11EdgeS002G005082F03LogY ^ 2))))) + ((q11EdgeS002G005082F03LogUp - q11EdgeS002G005082F03LogDown) / q11EdgeS002G005082F03LogDown)) + ((q11EdgeS002G005082F03LogK : Rat) * L2.hi))) = q11EdgeS002G005082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G005082F03LogValue : QI := ⟨((3902163391303 : Rat) / 1099511627776), ((3902163391305 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082F03LogValue_exact : logI q11EdgeS002G005082F03LogArgument = q11EdgeS002G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082F03LogArgument q11EdgeS002G005082F03LogK q11EdgeS002G005082F03LogPositive q11EdgeS002G005082F03LogValue q11EdgeS002G005082F03LogK_exact q11EdgeS002G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03LogArgument = N3.frac (1403161830573686787253112779956714827250921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (1403161830573686787253112779956714827250921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403161830573686787253112779956714827250920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F03LogPositive.lo = N3.frac (3902163391303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082F03LogPositive.hi = N3.frac (3902163391305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082F03LogValue.lo = N3.frac (3902163391303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082F03LogValue.hi = N3.frac (3902163391305) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902163391303 : Int) * 1099511627776 = (3902163391303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082F03LogPositive.lo = q11EdgeS002G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902163391305 : Int) * 1099511627776 = (3902163391305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082F03LogPositive.hi = q11EdgeS002G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082F03AtanMagnitude : Rat := ((394723132536524222863 : Rat) / 10025901670000000000)
def q11EdgeS002G005082F03AtanReduced : Rat := ((10025901670000000000 : Rat) / 394723132536524222863)
def q11EdgeS002G005082F03AtanRatio : Rat := ((10025901670000000000 : Rat) / 394723132536524222863)
def q11EdgeS002G005082F03AtanDown : Rat := ((27927411789 : Rat) / 1099511627776)
def q11EdgeS002G005082F03AtanUp : Rat := ((13963705895 : Rat) / 549755813888)
def q11EdgeS002G005082F03AtanIndex : Nat := 0
theorem q11EdgeS002G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082F03AtanArgument = q11EdgeS002G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082F03AtanArgument = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (0 : Int) * 10025901670000000000 ≤ (394723132536524222863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394723132536524222863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082F03AtanMagnitude = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394723132536524222863 : Int) * 10025901670000000000 = (394723132536524222863 : Int) * 10025901670000000000 := rfl
  have hBridge11 : q11EdgeS002G005082F03AtanArgument = q11EdgeS002G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082F03AtanMagnitude = q11EdgeS002G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G005082F03AtanMagnitude = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (1 : Int) * 10025901670000000000 < (394723132536524222863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384697230866524222862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10025901670000000000 * (394723132536524222863 : Int) = (10025901670000000000 : Int) * 1 * (394723132536524222863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082F03AtanMagnitude) = N3.frac (10025901670000000000) (394723132536524222863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082F03AtanReduced = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hInt14 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10025901670000000000 : Int) * 394723132536524222863 = (10025901670000000000 : Int) * 394723132536524222863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082F03AtanMagnitude) = q11EdgeS002G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082F03AtanIndex_exact : atIdx q11EdgeS002G005082F03AtanReduced = q11EdgeS002G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G005082F03AtanReduced = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (394723132536524222863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394723132536524222862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10025901670000000000 : Int) * 8 < (1 : Int) * 394723132536524222863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314515919176524222862 rfl
  have hBridge13 : q11EdgeS002G005082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082F03AtanIndex]
theorem q11EdgeS002G005082F03AtanRatio_exact : (q11EdgeS002G005082F03AtanReduced - (q11EdgeS002G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082F03AtanReduced * ((q11EdgeS002G005082F03AtanIndex : Rat) / 4)) = q11EdgeS002G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G005082F03AtanReduced = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10025901670000000000 : Int) * 1 - (0 : Int) * 394723132536524222863) * (394723132536524222863 : Int) = (10025901670000000000 : Int) * 394723132536524222863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082F03AtanReduced - ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (10025901670000000000) (394723132536524222863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10025901670000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 394723132536524222863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082F03AtanReduced * ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082F03AtanReduced * ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10025901670000000000 : Int) * 1 * (394723132536524222863 : Int) = (10025901670000000000 : Int) * 394723132536524222863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F03AtanReduced - ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F03AtanReduced * ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10025901670000000000) (394723132536524222863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082F03AtanRatio = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hInt35 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (394723132536524222863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10025901670000000000 : Int) * 394723132536524222863 = (10025901670000000000 : Int) * 394723132536524222863 := rfl
  have hBridge38 : ((q11EdgeS002G005082F03AtanReduced - ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F03AtanReduced * ((q11EdgeS002G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082F03AtanDown_exact : rdn q11EdgeS002G005082F03AtanRatio = q11EdgeS002G005082F03AtanDown := by
  have hBridge1 : q11EdgeS002G005082F03AtanRatio = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hInt2 : 0 < (394723132536524222863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27927411789 : Int) * 394723132536524222863 ≤ (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112280731251790468093 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 < ((27927411789 : Int)+1) * 394723132536524222863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282442401284733754769 rfl
  have hBridge5 : (rdn q11EdgeS002G005082F03AtanRatio) = N3.frac (27927411789) 1099511627776 := root129_rdn_cert (27927411789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27927411789 : Int) * 1099511627776 = (27927411789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082F03AtanRatio) = q11EdgeS002G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082F03AtanUp_exact : rup q11EdgeS002G005082F03AtanRatio = q11EdgeS002G005082F03AtanUp := by
  have hBridge1 : q11EdgeS002G005082F03AtanRatio = N3.frac (10025901670000000000) (394723132536524222863) := rfl
  have hInt2 : 0 < (394723132536524222863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27927411790 : Int)-1) * 394723132536524222863 < (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112280731251790468092 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 ≤ (27927411790 : Int) * 394723132536524222863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282442401284733754770 rfl
  have hBridge5 : (rup q11EdgeS002G005082F03AtanRatio) = N3.frac (27927411790) 1099511627776 := root129_rup_cert (27927411790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F03AtanUp = N3.frac (13963705895) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27927411790 : Int) * 549755813888 = (13963705895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082F03AtanRatio) = q11EdgeS002G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082F03AtanH0 : Rat := ((993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G005082F03AtanH1 : Rat := ((822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G005082F03AtanH2 : Rat := ((135984561806269028785790911261666135710157580686154472977036777334277569077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G005082F03AtanH3 : Rat := ((16068455320995450345835363690668278493658268012535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G005082F03AtanH4 : Rat := ((13291164552797829536143247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F03AtanP1 : Rat := ((779940329232376180521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082F03AtanP2 : Rat := ((608306917163107350428622952091528379831441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082F03AtanP3 : Rat := ((474443097246525731550485703135721576519235991390594589367560761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082F03AtanP4 : Rat := ((370037305468483547985152520848318269019907646782650209101336451982232535619572136481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082F03AtanP5 : Rat := ((288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082F03AtanP6 : Rat := ((225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082F03AtanH6_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 6 0 = q11EdgeS002G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082F03AtanH5_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 5 1 = q11EdgeS002G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-779940329232376180521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH6)) = q11EdgeS002G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 5 0 q11EdgeS002G005082F03AtanH6 q11EdgeS002G005082F03AtanH5 q11EdgeS002G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a7c9838753fd9826 : q11EdgeS002G005082F03AtanH4 = N3.frac (13291164552797829536143247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanH4_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 4 2 = q11EdgeS002G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH4 = N3.frac (13291164552797829536143247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7c9838753fd9826
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-779940329232376180521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-779940329232376180521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH5) = N3.frac (-779940329232376180521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-779940329232376180521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291164552797829536143247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH5)) = N3.frac (13291164552797829536143247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291164552797829536143247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291164552797829536143247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH5)) = q11EdgeS002G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 4 1 q11EdgeS002G005082F03AtanH5 q11EdgeS002G005082F03AtanH4 q11EdgeS002G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81021ee2767a6d27 : q11EdgeS002G005082F03AtanH3 = N3.frac (16068455320995450345835363690668278493658268012535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanH3_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 3 3 = q11EdgeS002G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH3 = N3.frac (16068455320995450345835363690668278493658268012535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81021ee2767a6d27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH4 = N3.frac (13291164552797829536143247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7c9838753fd9826
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-779940329232376180521 : Int) * (13291164552797829536143247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1151812806354536343595638458690674650998565743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH4) = N3.frac (-1151812806354536343595638458690674650998565743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1151812806354536343595638458690674650998565743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068455320995450345835363690668278493658268012535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH4)) = N3.frac (16068455320995450345835363690668278493658268012535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068455320995450345835363690668278493658268012535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068455320995450345835363690668278493658268012535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH4)) = q11EdgeS002G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 3 2 q11EdgeS002G005082F03AtanH4 q11EdgeS002G005082F03AtanH3 q11EdgeS002G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51e7eb584033acb7 : q11EdgeS002G005082F03AtanH2 = N3.frac (135984561806269028785790911261666135710157580686154472977036777334277569077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanH2_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 2 4 = q11EdgeS002G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH2 = N3.frac (135984561806269028785790911261666135710157580686154472977036777334277569077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51e7eb584033acb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH3 = N3.frac (16068455320995450345835363690668278493658268012535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81021ee2767a6d27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-779940329232376180521 : Int) * (16068455320995450345835363690668278493658268012535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12532436333312918424599259107718001711735874653637359665380033050830735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH3) = N3.frac (-12532436333312918424599259107718001711735874653637359665380033050830735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12532436333312918424599259107718001711735874653637359665380033050830735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135984561806269028785790911261666135710157580686154472977036777334277569077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH3)) = N3.frac (135984561806269028785790911261666135710157580686154472977036777334277569077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135984561806269028785790911261666135710157580686154472977036777334277569077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135984561806269028785790911261666135710157580686154472977036777334277569077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH3)) = q11EdgeS002G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 2 3 q11EdgeS002G005082F03AtanH3 q11EdgeS002G005082F03AtanH2 q11EdgeS002G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ab20e7c54d8cfa6 : q11EdgeS002G005082F03AtanH1 = N3.frac (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanH1_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 1 5 = q11EdgeS002G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH1 = N3.frac (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ab20e7c54d8cfa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH2 = N3.frac (135984561806269028785790911261666135710157580686154472977036777334277569077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51e7eb584033acb7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-779940329232376180521 : Int) * (135984561806269028785790911261666135710157580686154472977036777334277569077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-106059843905701873656062887517251985209040973941219427901414128416999704660721771885957999349117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH2) = N3.frac (-106059843905701873656062887517251985209040973941219427901414128416999704660721771885957999349117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-106059843905701873656062887517251985209040973941219427901414128416999704660721771885957999349117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH2)) = N3.frac (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH2)) = q11EdgeS002G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 1 4 q11EdgeS002G005082F03AtanH2 q11EdgeS002G005082F03AtanH1 q11EdgeS002G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6581eb2badd38062 : q11EdgeS002G005082F03AtanH0 = N3.frac (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanH0_exact : hsum (-q11EdgeS002G005082F03AtanDown ^ 2) 0 6 = q11EdgeS002G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge8 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (-779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F03AtanH0 = N3.frac (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6581eb2badd38062
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F03AtanH1 = N3.frac (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ab20e7c54d8cfa6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-779940329232376180521 : Int) * (822036829297833276101115168212725808166414118185487658145906776626303595311564446443182529472534409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-213713225094563567663091789534719094062038522471929463418823990125659835154578526494890030296489034419247873245722682363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH1) = N3.frac (-213713225094563567663091789534719094062038522471929463418823990125659835154578526494890030296489034419247873245722682363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-213713225094563567663091789534719094062038522471929463418823990125659835154578526494890030296489034419247873245722682363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH1)) = N3.frac (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F03AtanDown ^ 2)) * q11EdgeS002G005082F03AtanH1)) = q11EdgeS002G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F03AtanDown ^ 2) 0 5 q11EdgeS002G005082F03AtanH1 q11EdgeS002G005082F03AtanH0 q11EdgeS002G005082F03AtanH1_exact hBridge33
theorem q11EdgeS002G005082F03AtanP0_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb091a26b386d5c1 : q11EdgeS002G005082F03AtanP1 = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP1_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP1 = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb091a26b386d5c1
  have hBridge2 : q11EdgeS002G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP0 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (779940329232376180521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (779940329232376180521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP0 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 0 q11EdgeS002G005082F03AtanP0 q11EdgeS002G005082F03AtanP1 q11EdgeS002G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4441196ade36c466 : q11EdgeS002G005082F03AtanP2 = N3.frac (608306917163107350428622952091528379831441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP2_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP2 = N3.frac (608306917163107350428622952091528379831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4441196ade36c466
  have hBridge2 : q11EdgeS002G005082F03AtanP1 = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb091a26b386d5c1
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (779940329232376180521 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (608306917163107350428622952091528379831441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP1 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (608306917163107350428622952091528379831441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608306917163107350428622952091528379831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (608306917163107350428622952091528379831441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP1 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 1 q11EdgeS002G005082F03AtanP1 q11EdgeS002G005082F03AtanP2 q11EdgeS002G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae86caa3dd081b9d : q11EdgeS002G005082F03AtanP3 = N3.frac (474443097246525731550485703135721576519235991390594589367560761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP3_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP3 = N3.frac (474443097246525731550485703135721576519235991390594589367560761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae86caa3dd081b9d
  have hBridge2 : q11EdgeS002G005082F03AtanP2 = N3.frac (608306917163107350428622952091528379831441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4441196ade36c466
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608306917163107350428622952091528379831441 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (474443097246525731550485703135721576519235991390594589367560761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP2 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (474443097246525731550485703135721576519235991390594589367560761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474443097246525731550485703135721576519235991390594589367560761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (474443097246525731550485703135721576519235991390594589367560761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP2 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 2 q11EdgeS002G005082F03AtanP2 q11EdgeS002G005082F03AtanP3 q11EdgeS002G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_398c8a9a66f8151f : q11EdgeS002G005082F03AtanP4 = N3.frac (370037305468483547985152520848318269019907646782650209101336451982232535619572136481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP4_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP4 = N3.frac (370037305468483547985152520848318269019907646782650209101336451982232535619572136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_398c8a9a66f8151f
  have hBridge2 : q11EdgeS002G005082F03AtanP3 = N3.frac (474443097246525731550485703135721576519235991390594589367560761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae86caa3dd081b9d
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474443097246525731550485703135721576519235991390594589367560761 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (370037305468483547985152520848318269019907646782650209101336451982232535619572136481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP3 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (370037305468483547985152520848318269019907646782650209101336451982232535619572136481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370037305468483547985152520848318269019907646782650209101336451982232535619572136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (370037305468483547985152520848318269019907646782650209101336451982232535619572136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP3 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 3 q11EdgeS002G005082F03AtanP3 q11EdgeS002G005082F03AtanP4 q11EdgeS002G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c764417a19be1344 : q11EdgeS002G005082F03AtanP5 = N3.frac (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP5_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP5 = N3.frac (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c764417a19be1344
  have hBridge2 : q11EdgeS002G005082F03AtanP4 = N3.frac (370037305468483547985152520848318269019907646782650209101336451982232535619572136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_398c8a9a66f8151f
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370037305468483547985152520848318269019907646782650209101336451982232535619572136481 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP4 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP4 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 4 q11EdgeS002G005082F03AtanP4 q11EdgeS002G005082F03AtanP5 q11EdgeS002G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_752ed923e01a8397 : q11EdgeS002G005082F03AtanP6 = N3.frac (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanP6_exact : (q11EdgeS002G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G005082F03AtanP6 = N3.frac (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_752ed923e01a8397
  have hBridge2 : q11EdgeS002G005082F03AtanP5 = N3.frac (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c764417a19be1344
  have hBridge3 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27927411789 : Int) * (27927411789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (779940329232376180521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F03AtanDown ^ 2) = (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanDown) := pow_two q11EdgeS002G005082F03AtanDown
  have hBridge10 : (q11EdgeS002G005082F03AtanDown ^ 2) = N3.frac (779940329232376180521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288607017855350413241675897648333077848464299722308296649928576539645702533814226947957299616690505686601 : Int) * (779940329232376180521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F03AtanP5 * (q11EdgeS002G005082F03AtanDown ^ 2)) = N3.frac (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F03AtanP5 * (q11EdgeS002G005082F03AtanDown ^ 2)) = q11EdgeS002G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F03AtanDown ^ 2) 5 q11EdgeS002G005082F03AtanP5 q11EdgeS002G005082F03AtanP6 q11EdgeS002G005082F03AtanP5_exact hBridge19
def q11EdgeS002G005082F03AtanSeries : QI := ⟨((436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Rat) / (5005 * 2 ^ 520)), ((436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082F03AtanShifted : QI := ⟨((436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Rat) / (5005 * 2 ^ 520)), ((436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082F03AtanPositive : QI := ⟨((506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G005082F03AtanValue : QI := ⟨((1699187417869 : Rat) / 1099511627776), ((1699187417871 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c70d9a81709f5926 : q11EdgeS002G005082F03AtanSeries.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4a5dc767eb7800a : q11EdgeS002G005082F03AtanSeries.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanSeries_exact : atser q11EdgeS002G005082F03AtanRatio = q11EdgeS002G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082F03AtanRatio q11EdgeS002G005082F03AtanDown q11EdgeS002G005082F03AtanUp q11EdgeS002G005082F03AtanH0 q11EdgeS002G005082F03AtanP6 q11EdgeS002G005082F03AtanSeries
    q11EdgeS002G005082F03AtanDown_exact q11EdgeS002G005082F03AtanUp_exact q11EdgeS002G005082F03AtanH0_exact q11EdgeS002G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03AtanDown = N3.frac (27927411789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082F03AtanUp = N3.frac (13963705895) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082F03AtanH0 = N3.frac (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6581eb2badd38062
  have hBridge7 : q11EdgeS002G005082F03AtanP6 = N3.frac (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_752ed923e01a8397
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27927411789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27927411789 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27927411789 : Int) * (993952489838365243449865789431624852522874691716779122976385028278023674641329281405918570982556576068403473336262062267397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27758520482417864204409636878240551515772717057620917928119776007334776740799359720166548793632283835852206431659672278959955048143233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) = N3.frac (27758520482417864204409636878240551515772717057620917928119776007334776740799359720166548793632283835852206431659672278959955048143233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27927411789 : Int) * (225096252524876272194781034016370854231217624743022027923469854725972773221392477076049964048929755224311711885745371026899121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) = N3.frac (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat)) = N3.frac (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27758520482417864204409636878240551515772717057620917928119776007334776740799359720166548793632283835852206431659672278959955048143233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) - ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat))) = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27758520482417864204409636878240551515772717057620917928119776007334776740799359720166548793632283835852206431659672278959955048143233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6286355736422950619858900753662405413452907625072851478116599210660249391356139771289590015533107018884327241928736695868801547929137469 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436253897631454345545776061394178081530308991104214351188197555470720994850658442581575977868554286989941782910067368748800961773429435878331239327195508116669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) + ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat))) = N3.frac (436253897631454345545776061394178081530308991104214351188197555470720994850658442581575977868554286989941782910067368748800961773429435878331239327195508116669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13963705895 : Int) * 1099511627776 - (27927411789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G005082F03AtanUp - q11EdgeS002G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((436253897631454345545776061394178081530308991104214351188197555470720994850658442581575977868554286989941782910067368748800961773429435878331239327195508116669 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) + ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F03AtanUp - q11EdgeS002G005082F03AtanDown)) = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082F03AtanSeries.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c70d9a81709f5926
  have hBridge52 : q11EdgeS002G005082F03AtanSeries.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a5dc767eb7800a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) - ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat))) = q11EdgeS002G005082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanH0) + ((q11EdgeS002G005082F03AtanDown * q11EdgeS002G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F03AtanUp - q11EdgeS002G005082F03AtanDown)) = q11EdgeS002G005082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e43c76a48b28c690 : q11EdgeS002G005082F03AtanShifted.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd6cc2ce4f50439 : q11EdgeS002G005082F03AtanShifted.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanShifted_exact : atanS q11EdgeS002G005082F03AtanReduced = q11EdgeS002G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082F03AtanReduced q11EdgeS002G005082F03AtanRatio q11EdgeS002G005082F03AtanIndex q11EdgeS002G005082F03AtanSeries q11EdgeS002G005082F03AtanShifted
    q11EdgeS002G005082F03AtanIndex_exact q11EdgeS002G005082F03AtanRatio_exact q11EdgeS002G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03AtanSeries.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c70d9a81709f5926
  have hBridge5 : q11EdgeS002G005082F03AtanSeries.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a5dc767eb7800a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082F03AtanSeries.lo) = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082F03AtanSeries.hi) = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082F03AtanShifted.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e43c76a48b28c690
  have hBridge17 : q11EdgeS002G005082F03AtanShifted.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd6cc2ce4f50439
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082F03AtanSeries.lo) = q11EdgeS002G005082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082F03AtanSeries.hi) = q11EdgeS002G005082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a637aeffb4582dc0 : q11EdgeS002G005082F03AtanPositive.lo = N3.frac (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3279193e38b50e8 : q11EdgeS002G005082F03AtanPositive.hi = N3.frac (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F03AtanPositive_exact : atanP q11EdgeS002G005082F03AtanMagnitude = q11EdgeS002G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082F03AtanMagnitude q11EdgeS002G005082F03AtanReduced q11EdgeS002G005082F03AtanShifted q11EdgeS002G005082F03AtanPositive
    q11EdgeS002G005082F03AtanReduced_exact q11EdgeS002G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03AtanMagnitude = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (1 : Int) * 10025901670000000000 < (394723132536524222863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384697230866524222862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082F03AtanShifted.lo = N3.frac (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e43c76a48b28c690
  have hBridge24 : q11EdgeS002G005082F03AtanShifted.hi = N3.frac (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd6cc2ce4f50439
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (436253897647078697040107602512242975665423788464486084892235736080771075433583428134368904797256419035774560225722302539063601921021152996606077195153490447549 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F03AtanShifted.hi) = N3.frac (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (436253897631454345540935567477132409553017637523894299019838816599414899212508661189367585837210059366048798598106876344260029797144308622512262135290072265539 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F03AtanShifted.lo) = N3.frac (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082F03AtanPositive.lo = N3.frac (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a637aeffb4582dc0
  have hBridge46 : q11EdgeS002G005082F03AtanPositive.hi = N3.frac (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3279193e38b50e8
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F03AtanShifted.hi) = q11EdgeS002G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F03AtanShifted.lo) = q11EdgeS002G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082F03AtanValue_exact : atanI q11EdgeS002G005082F03AtanArgument = q11EdgeS002G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082F03AtanArgument q11EdgeS002G005082F03AtanMagnitude q11EdgeS002G005082F03AtanPositive q11EdgeS002G005082F03AtanValue
    q11EdgeS002G005082F03AtanMagnitude_exact q11EdgeS002G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03AtanArgument = N3.frac (394723132536524222863) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (0 : Int) * 10025901670000000000 ≤ (394723132536524222863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394723132536524222863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F03AtanPositive.lo = N3.frac (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a637aeffb4582dc0
  have hBridge10 : q11EdgeS002G005082F03AtanPositive.hi = N3.frac (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3279193e38b50e8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699187417869 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47688145027933528479534325703352839478361168375585583568076614850462309636797522242287487341958205747909194743532712752481115122157307705761185216022870008901416527748661248 rfl
  have hInt13 : (506376294546759355365058871580157160743593757050481294970209907499957026103891852373860456167810785555104076285772847791017813536346965450215949489394505866737466244020562423 : Int) * 1099511627776 < ((1699187417869 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279978254822470272708785962949089835658524700433325201859200851095960683383310400701527848899864800382894562337636050355541532258085820138877000395673667591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G005082F03AtanPositive.lo) = N3.frac (1699187417869) 1099511627776 := root129_rdn_cert (1699187417869 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699187417871 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47688146930811126805831808165897625392581885116790969150537245541375744372903427196327327116726294821872799618039291129445953477442693993969788872191697087319828135344603135 rfl
  have hInt17 : (506376294547057366221402480736908694636628066145656040882828177013552593524014437498411474463905861754099843671854388400643763247577486625796609430776148641085054449911076361 : Int) * 1099511627776 ≤ (1699187417871 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279978252919592674382488480486545049744303983692119816276740220405047248647204495747488009125096711308930957463129471978576693902800433850668396739504840512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G005082F03AtanPositive.hi) = N3.frac (1699187417871) 1099511627776 := root129_rup_cert (1699187417871 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082F03AtanValue.lo = N3.frac (1699187417869) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082F03AtanValue.hi = N3.frac (1699187417871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699187417869 : Int) * 1099511627776 = (1699187417869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082F03AtanPositive.lo) = q11EdgeS002G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699187417871 : Int) * 1099511627776 = (1699187417871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082F03AtanPositive.hi) = q11EdgeS002G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082F03 : EV := ⟨⟨((5274805227347 : Rat) / 1099511627776), ((2637402613677 : Rat) / 549755813888)⟩, ⟨((3902163391303 : Rat) / 2199023255552), ((3902163391305 : Rat) / 2199023255552)⟩, ⟨((1699187417869 : Rat) / 1099511627776), ((1699187417871 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082F03AtU_exact : edge q11EdgeS002G005082F03U q11EdgeS002G005082Y = q11EdgeS002G005082F03 := by
  refine q11Edge082_exact q11EdgeS002G005082F03U q11EdgeS002G005082Y q11EdgeS002G005082F03LogArgument q11EdgeS002G005082F03AtanArgument q11EdgeS002G005082F03LogValue q11EdgeS002G005082F03AtanValue q11EdgeS002G005082F03
    q11EdgeS002G005082F03LogArgument_exact q11EdgeS002G005082F03AtanArgument_exact q11EdgeS002G005082F03LogValue_exact q11EdgeS002G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F03U = N3.frac (1184169397609572668589) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (1184169397609572668589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184169397609572668589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082F03LogValue.lo = N3.frac (3902163391303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082F03LogValue.hi = N3.frac (3902163391305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902163391303 : Int) * (2199023255552 : Int) = (3902163391303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) = N3.frac (3902163391303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902163391305 : Int) * (2199023255552 : Int) = (3902163391305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) = N3.frac (3902163391305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082F03AtanValue.lo = N3.frac (1699187417869) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082F03AtanValue.hi = N3.frac (1699187417871) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902163391303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703140135751 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703140135751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1184169397609572668589 : Int) * (1703140135751 : Int) * (441701436750732753095737999360000 : Int) = (2016806428596947489677768793625339 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (2016806428596947489677768793625339) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1699187417869 : Int) * (345079247461509963356045312 : Int) = (79855715486511538787015625 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.lo) = N3.frac (79855715486511538787015625) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016806428596947489677768793625339 : Int) * 345079247461509963356045312 + (79855715486511538787015625 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (2119021744419682259325148793625339 : Int) * 441701436750732753095737999360000 * 345079247461509963356045312 := rfl
  have hBridge57 : ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.lo)) = N3.frac (2119021744419682259325148793625339) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902163391305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703140135753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703140135753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1184169397609572668589 : Int) * (1703140135753 : Int) * (441701436750732753095737999360000 : Int) = (2016806428599315828472987938962517 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (2016806428599315828472987938962517) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1699187417871 : Int) * (345079247461509963356045312 : Int) = (79855715486605531615171875 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.hi) = N3.frac (79855715486605531615171875) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2016806428599315828472987938962517 : Int) * 345079247461509963356045312 + (79855715486605531615171875 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (2119021744422170908940407938962517 : Int) * 441701436750732753095737999360000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.hi)) = N3.frac (2119021744422170908940407938962517) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5274805227347 : Int) * 441701436750732753095737999360000 ≤ (2119021744419682259325148793625339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178464781300209561527435671896064 rfl
  have hInt80 : (2119021744419682259325148793625339 : Int) * 1099511627776 < ((5274805227347 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263236655450523191568302327463935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.lo))) = N3.frac (5274805227347) 1099511627776 := root129_rdn_cert (5274805227347 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5274805227354 : Int)-1) * 441701436750732753095737999360000 < (2119021744422170908940407938962517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264555350233512060704150825992191 rfl
  have hInt84 : (2119021744422170908940407938962517 : Int) * 1099511627776 ≤ (5274805227354 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177146086517220692391587173367808 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.hi))) = N3.frac (5274805227354) 1099511627776 := root129_rup_cert (5274805227354 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082F03.g.lo = N3.frac (5274805227347) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5274805227347 : Int) * 1099511627776 = (5274805227347 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.lo))) = q11EdgeS002G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082F03.g.hi = N3.frac (2637402613677) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5274805227354 : Int) * 549755813888 = (2637402613677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F03AtanValue.hi))) = q11EdgeS002G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082F03.l.lo = N3.frac (3902163391303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902163391303 : Int) * 2199023255552 = (3902163391303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.lo) = q11EdgeS002G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082F03.l.hi = N3.frac (3902163391305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902163391305 : Int) * 2199023255552 = (3902163391305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F03LogValue.hi) = q11EdgeS002G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082F03.a.lo = N3.frac (1699187417869) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699187417869 : Int) * 1099511627776 = (1699187417869 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082F03AtanValue.lo = q11EdgeS002G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082F03.a.hi = N3.frac (1699187417871) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699187417871 : Int) * 1099511627776 = (1699187417871 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082F03AtanValue.hi = q11EdgeS002G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082F03_exact : edge (q11EdgeS002G005082X + frequencyEdge 3) q11EdgeS002G005082Y = q11EdgeS002G005082F03 := by
  rw [q11EdgeS002G005082F03U_exact]
  exact q11EdgeS002G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
