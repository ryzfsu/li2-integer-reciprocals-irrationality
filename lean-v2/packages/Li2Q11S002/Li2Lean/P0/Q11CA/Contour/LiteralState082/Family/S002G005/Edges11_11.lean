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
def q11EdgeS002G005082F02U : Rat := ((983306839364431863589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082F02LogArgument : Rat := ((967797008679537187866068153540951503960921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082F02AtanArgument : Rat := ((983306839364431863589 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082F02U_exact : q11EdgeS002G005082X + frequencyEdge 2 = q11EdgeS002G005082F02U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 2 + (5 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (983306839364431863589 : Int) * 200862558245140805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G005082X + frequencyEdge 2) = N3.frac (983306839364431863589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082F02U = N3.frac (983306839364431863589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (983306839364431863589 : Int) * 200862558245140805000 = (983306839364431863589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X + frequencyEdge 2) = q11EdgeS002G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082F02LogArgument_exact : q11EdgeS002G005082F02U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082F02LogArgument := by
  have hBridge1 : q11EdgeS002G005082F02U = N3.frac (983306839364431863589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983306839364431863589 : Int) * (983306839364431863589 : Int) * (40345767304782582385052394276048025000000 : Int) = (966892340340868608765968153540951503960921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082F02U * q11EdgeS002G005082F02U) = N3.frac (966892340340868608765968153540951503960921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02U ^ 2) = (q11EdgeS002G005082F02U * q11EdgeS002G005082F02U) := pow_two q11EdgeS002G005082F02U
  have hBridge8 : (q11EdgeS002G005082F02U ^ 2) = N3.frac (966892340340868608765968153540951503960921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((966892340340868608765968153540951503960921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082F02U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082F02LogArgument = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 = (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082F02U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082F02AtanArgument_exact : q11EdgeS002G005082F02U / q11EdgeS002G005082Y = q11EdgeS002G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G005082F02U = N3.frac (983306839364431863589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (983306839364431863589 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (983306839364431863589 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082F02U / q11EdgeS002G005082Y) = N3.frac (983306839364431863589) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082F02AtanArgument = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (983306839364431863589 : Int) * 30077705010000000000 = (983306839364431863589 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082F02U / q11EdgeS002G005082Y) = q11EdgeS002G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082F02LogK : Int := 5
def q11EdgeS002G005082F02LogDown : Rat := ((824206706997 : Rat) / 1099511627776)
def q11EdgeS002G005082F02LogUp : Rat := ((412103353499 : Rat) / 549755813888)
def q11EdgeS002G005082F02LogY : Rat := ((-275304920779 : Rat) / 1923718334773)
theorem q11EdgeS002G005082F02LogK_exact : logRed q11EdgeS002G005082F02LogArgument = q11EdgeS002G005082F02LogK := by
  have hBridge1 : q11EdgeS002G005082F02LogArgument = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5255114779203235125120950874742326357481 : Int) * 967797008679537187866068153540951503960921 + (-126057445509968957229004351617498877147428 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082F02LogArgument.num = (967797008679537187866068153540951503960921 : Int) ∧ q11EdgeS002G005082F02LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (5255114779203235125120950874742326357481) (-126057445509968957229004351617498877147428) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 967797008679537187866068153540951503960921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (967797008679537187866068153540951503960921 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 967797008679537187866068153540951503960921 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1291064553753042636321676616833536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967797008679537187866068153540951503960921 : Int) * 1 * (1291064553753042636321676616833536800000000 : Int) = (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082F02LogArgument / pow2z (5 : Int)) = N3.frac (967797008679537187866068153540951503960921) (1291064553753042636321676616833536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1291064553753042636321676616833536800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291064553753042636321676616833536799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (967797008679537187866068153540951503960921 : Int) * 3 ≤ (4 : Int) * 1291064553753042636321676616833536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2260867188973558981688502006711292688117237 rfl
  have hBridge42 : (q11EdgeS002G005082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1291064553753042636321676616833536800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291064553753042636321676616833536799999999 rfl
  have hInt45 : (2 : Int) * 1291064553753042636321676616833536800000000 ≤ (967797008679537187866068153540951503960921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321261918532526290954851226955780911882763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 967797008679537187866068153540951503960921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G005082F02LogDown_exact : rdn (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK) = q11EdgeS002G005082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogArgument = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1291064553753042636321676616833536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967797008679537187866068153540951503960921 : Int) * 1 * (1291064553753042636321676616833536800000000 : Int) = (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK) = N3.frac (967797008679537187866068153540951503960921) (1291064553753042636321676616833536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1291064553753042636321676616833536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824206706997 : Int) * 1291064553753042636321676616833536800000000 ≤ (967797008679537187866068153540951503960921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634964920917562206461183155130570602141696 rfl
  have hInt18 : (967797008679537187866068153540951503960921 : Int) * 1099511627776 < ((824206706997 : Int)+1) * 1291064553753042636321676616833536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656099632835480429860493461702966197858303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK)) = N3.frac (824206706997) 1099511627776 := root129_rdn_cert (824206706997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F02LogDown = N3.frac (824206706997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824206706997 : Int) * 1099511627776 = (824206706997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK)) = q11EdgeS002G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F02LogUp_exact : rup (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK) = q11EdgeS002G005082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogArgument = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1291064553753042636321676616833536800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967797008679537187866068153540951503960921 : Int) * 1 * (1291064553753042636321676616833536800000000 : Int) = (967797008679537187866068153540951503960921 : Int) * 40345767304782582385052394276048025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK) = N3.frac (967797008679537187866068153540951503960921) (1291064553753042636321676616833536800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1291064553753042636321676616833536800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824206706998 : Int)-1) * 1291064553753042636321676616833536800000000 < (967797008679537187866068153540951503960921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634964920917562206461183155130570602141695 rfl
  have hInt18 : (967797008679537187866068153540951503960921 : Int) * 1099511627776 ≤ (824206706998 : Int) * 1291064553753042636321676616833536800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656099632835480429860493461702966197858304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK)) = N3.frac (824206706998) 1099511627776 := root129_rup_cert (824206706998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F02LogUp = N3.frac (412103353499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824206706998 : Int) * 549755813888 = (412103353499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082F02LogArgument / pow2z q11EdgeS002G005082F02LogK)) = q11EdgeS002G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F02LogY_exact : logCoordinate q11EdgeS002G005082F02LogDown = q11EdgeS002G005082F02LogY := by
  have hBridge1 : q11EdgeS002G005082F02LogDown = N3.frac (824206706997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824206706997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275304920779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082F02LogDown - (1 : Rat)) = N3.frac (-275304920779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824206706997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923718334773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082F02LogDown + (1 : Rat)) = N3.frac (1923718334773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275304920779 : Int) * 1099511627776 * (1923718334773 : Int) = (-275304920779 : Int) * 1099511627776 * (1923718334773 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082F02LogDown - (1 : Rat)) / (q11EdgeS002G005082F02LogDown + (1 : Rat))) = N3.frac (-275304920779) (1923718334773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082F02LogDown = ((q11EdgeS002G005082F02LogDown - (1 : Rat)) / (q11EdgeS002G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082F02LogDown = N3.frac (-275304920779) (1923718334773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt23 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275304920779 : Int) * 1923718334773 = (-275304920779 : Int) * 1923718334773 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082F02LogDown = q11EdgeS002G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082F02LogH0 : Rat := ((345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036 : Rat) / 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255)
def q11EdgeS002G005082F02LogH1 : Rat := ((31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341 : Rat) / 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095)
def q11EdgeS002G005082F02LogH2 : Rat := ((5092051761049657829760588378483958523573619984743909193673722636934781400736 : Rat) / 25087310458007308808745872273517695685060842451581373638223233725228036250055)
def q11EdgeS002G005082F02LogH3 : Rat := ((1377776491263950887149115156753703008046478150292415 : Rat) / 9490720233867543466209477537137522195934600246363813)
def q11EdgeS002G005082F02LogH4 : Rat := ((41389749741606028304278388 : Rat) / 366368530922638605995191371)
def q11EdgeS002G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F02LogP1 : Rat := ((75792799405131465966841 : Rat) / 3700692231541804100961529)
def q11EdgeS002G005082F02LogP2 : Rat := ((5744548441666496701331745872359647438911519281 : Rat) / 13695122992593857815598091684181128709862338017841)
def q11EdgeS002G005082F02LogP3 : Rat := ((435395407712289341008079857140309407537339044437253220171928878161321 : Rat) / 50681435268701633957062368229328678151638065558750249774188350960056638889)
def q11EdgeS002G005082F02LogP4 : Rat := ((32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961 : Rat) / 187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281)
def q11EdgeS002G005082F02LogP5 : Rat := ((2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201 : Rat) / 694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649)
def q11EdgeS002G005082F02LogP6 : Rat := ((189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041 : Rat) / 2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321)
theorem q11EdgeS002G005082F02LogH6_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 6 0 = q11EdgeS002G005082F02LogH6 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082F02LogH5_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 5 1 = q11EdgeS002G005082F02LogH5 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3700692231541804100961529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH6)) = q11EdgeS002G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 5 0 q11EdgeS002G005082F02LogH6 q11EdgeS002G005082F02LogH5 q11EdgeS002G005082F02LogH6_exact hBridge32
theorem q11EdgeS002G005082F02LogH4_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 4 2 = q11EdgeS002G005082F02LogH4 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH4 = N3.frac (41389749741606028304278388) (366368530922638605995191371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40707614546959845110576819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (1 : Int) * (40707614546959845110576819 : Int) = (75792799405131465966841 : Int) * 3700692231541804100961529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH5) = N3.frac (75792799405131465966841) (40707614546959845110576819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40707614546959845110576819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366368530922638605995191371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40707614546959845110576819 + (75792799405131465966841 : Int) * 9) * (366368530922638605995191371 : Int) = (41389749741606028304278388 : Int) * 9 * 40707614546959845110576819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH5)) = N3.frac (41389749741606028304278388) (366368530922638605995191371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366368530922638605995191371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366368530922638605995191371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41389749741606028304278388 : Int) * 366368530922638605995191371 = (41389749741606028304278388 : Int) * 366368530922638605995191371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH5)) = q11EdgeS002G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 4 1 q11EdgeS002G005082F02LogH5 q11EdgeS002G005082F02LogH4 q11EdgeS002G005082F02LogH5_exact hBridge32
theorem q11EdgeS002G005082F02LogH3_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 3 3 = q11EdgeS002G005082F02LogH3 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH3 = N3.frac (1377776491263950887149115156753703008046478150292415) (9490720233867543466209477537137522195934600246363813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH4 = N3.frac (41389749741606028304278388) (366368530922638605995191371) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366368530922638605995191371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1355817176266791923744211076733931742276371463766259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (41389749741606028304278388 : Int) * (1355817176266791923744211076733931742276371463766259 : Int) = (3137044999594137629272011431395895110015240932308 : Int) * 3700692231541804100961529 * 366368530922638605995191371 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH4) = N3.frac (3137044999594137629272011431395895110015240932308) (1355817176266791923744211076733931742276371463766259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1355817176266791923744211076733931742276371463766259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9490720233867543466209477537137522195934600246363813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1355817176266791923744211076733931742276371463766259 + (3137044999594137629272011431395895110015240932308 : Int) * 7) * (9490720233867543466209477537137522195934600246363813 : Int) = (1377776491263950887149115156753703008046478150292415 : Int) * 7 * 1355817176266791923744211076733931742276371463766259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH4)) = N3.frac (1377776491263950887149115156753703008046478150292415) (9490720233867543466209477537137522195934600246363813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9490720233867543466209477537137522195934600246363813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9490720233867543466209477537137522195934600246363813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1377776491263950887149115156753703008046478150292415 : Int) * 9490720233867543466209477537137522195934600246363813 = (1377776491263950887149115156753703008046478150292415 : Int) * 9490720233867543466209477537137522195934600246363813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH4)) = q11EdgeS002G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 3 2 q11EdgeS002G005082F02LogH4 q11EdgeS002G005082F02LogH3 q11EdgeS002G005082F02LogH4_exact hBridge32
theorem q11EdgeS002G005082F02LogH2_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 2 4 = q11EdgeS002G005082F02LogH2 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH2 = N3.frac (5092051761049657829760588378483958523573619984743909193673722636934781400736) (25087310458007308808745872273517695685060842451581373638223233725228036250055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH3 = N3.frac (1377776491263950887149115156753703008046478150292415) (9490720233867543466209477537137522195934600246363813) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9490720233867543466209477537137522195934600246363813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5017462091601461761749174454703539137012168490316274727644646745045607250011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (1377776491263950887149115156753703008046478150292415 : Int) * (5017462091601461761749174454703539137012168490316274727644646745045607250011 : Int) = (14917933889639213602282784756083877312290298885526893205815178377834830145 : Int) * 3700692231541804100961529 * 9490720233867543466209477537137522195934600246363813 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH3) = N3.frac (14917933889639213602282784756083877312290298885526893205815178377834830145) (5017462091601461761749174454703539137012168490316274727644646745045607250011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5017462091601461761749174454703539137012168490316274727644646745045607250011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25087310458007308808745872273517695685060842451581373638223233725228036250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5017462091601461761749174454703539137012168490316274727644646745045607250011 + (14917933889639213602282784756083877312290298885526893205815178377834830145 : Int) * 5) * (25087310458007308808745872273517695685060842451581373638223233725228036250055 : Int) = (5092051761049657829760588378483958523573619984743909193673722636934781400736 : Int) * 5 * 5017462091601461761749174454703539137012168490316274727644646745045607250011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH3)) = N3.frac (5092051761049657829760588378483958523573619984743909193673722636934781400736) (25087310458007308808745872273517695685060842451581373638223233725228036250055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25087310458007308808745872273517695685060842451581373638223233725228036250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25087310458007308808745872273517695685060842451581373638223233725228036250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5092051761049657829760588378483958523573619984743909193673722636934781400736 : Int) * 25087310458007308808745872273517695685060842451581373638223233725228036250055 = (5092051761049657829760588378483958523573619984743909193673722636934781400736 : Int) * 25087310458007308808745872273517695685060842451581373638223233725228036250055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH3)) = q11EdgeS002G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 2 3 q11EdgeS002G005082F02LogH3 q11EdgeS002G005082F02LogH2 q11EdgeS002G005082F02LogH3_exact hBridge32
theorem q11EdgeS002G005082F02LogH1_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 1 5 = q11EdgeS002G005082F02LogH1 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH1 = N3.frac (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341) (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH2 = N3.frac (5092051761049657829760588378483958523573619984743909193673722636934781400736) (25087310458007308808745872273517695685060842451581373638223233725228036250055) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25087310458007308808745872273517695685060842451581373638223233725228036250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (5092051761049657829760588378483958523573619984743909193673722636934781400736 : Int) * (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) = (385940857685783139642902724116810587922289765302504818653384432532737755440668866415588742508994976 : Int) * 3700692231541804100961529 * 25087310458007308808745872273517695685060842451581373638223233725228036250055 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH2) = N3.frac (385940857685783139642902724116810587922289765302504818653384432532737755440668866415588742508994976) (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 + (385940857685783139642902724116810587922289765302504818653384432532737755440668866415588742508994976 : Int) * 3) * (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) = (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341 : Int) * 3 * 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH2)) = N3.frac (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341) (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341 : Int) * 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 = (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341 : Int) * 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH2)) = q11EdgeS002G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 1 4 q11EdgeS002G005082F02LogH2 q11EdgeS002G005082F02LogH1 q11EdgeS002G005082F02LogH2_exact hBridge32
theorem q11EdgeS002G005082F02LogH0_exact : hsum (q11EdgeS002G005082F02LogY ^ 2) 0 6 = q11EdgeS002G005082F02LogH0 := by
  have hBridge1 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt2 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge6 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge8 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F02LogH0 = N3.frac (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036) (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F02LogH1 = N3.frac (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341) (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095) := rfl
  have hInt19 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75792799405131465966841 : Int) * (31332745831760818852305278942732538104642190161597055715774261830231549026953629865921659640168706341 : Int) * (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) = (2374796519638616810935872077504977916609558949610186837464241456119021168728733879460146946271189084243922634244471772438781 : Int) * 3700692231541804100961529 * 92840414922225107137987128655847182550159701188883652691362632193096433814538882998518212692979134095 := rfl
  have hBridge23 : ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH1) = N3.frac (2374796519638616810935872077504977916609558949610186837464241456119021168728733879460146946271189084243922634244471772438781) (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 + (2374796519638616810935872077504977916609558949610186837464241456119021168728733879460146946271189084243922634244471772438781 : Int) * 1) * (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) = (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036 : Int) * 1 * 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH1)) = N3.frac (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036) (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036 : Int) * 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 = (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036 : Int) * 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F02LogY ^ 2) * q11EdgeS002G005082F02LogH1)) = q11EdgeS002G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 0 5 q11EdgeS002G005082F02LogH1 q11EdgeS002G005082F02LogH0 q11EdgeS002G005082F02LogH1_exact hBridge32
theorem q11EdgeS002G005082F02LogP0_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F02LogP0 := by
  have hBridge1 : q11EdgeS002G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082F02LogP1_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F02LogP1 := by
  have hBridge1 : q11EdgeS002G005082F02LogP1 = N3.frac (75792799405131465966841) (3700692231541804100961529) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75792799405131465966841 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP0 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75792799405131465966841 : Int) * 3700692231541804100961529 = (75792799405131465966841 : Int) * 3700692231541804100961529 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP0 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 0 q11EdgeS002G005082F02LogP0 q11EdgeS002G005082F02LogP1 q11EdgeS002G005082F02LogP0_exact hBridge19
theorem q11EdgeS002G005082F02LogP2_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F02LogP2 := by
  have hBridge1 : q11EdgeS002G005082F02LogP2 = N3.frac (5744548441666496701331745872359647438911519281) (13695122992593857815598091684181128709862338017841) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP1 = N3.frac (75792799405131465966841) (3700692231541804100961529) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13695122992593857815598091684181128709862338017841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75792799405131465966841 : Int) * (75792799405131465966841 : Int) * (13695122992593857815598091684181128709862338017841 : Int) = (5744548441666496701331745872359647438911519281 : Int) * 3700692231541804100961529 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP1 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (5744548441666496701331745872359647438911519281) (13695122992593857815598091684181128709862338017841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13695122992593857815598091684181128709862338017841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13695122992593857815598091684181128709862338017841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5744548441666496701331745872359647438911519281 : Int) * 13695122992593857815598091684181128709862338017841 = (5744548441666496701331745872359647438911519281 : Int) * 13695122992593857815598091684181128709862338017841 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP1 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 1 q11EdgeS002G005082F02LogP1 q11EdgeS002G005082F02LogP2 q11EdgeS002G005082F02LogP1_exact hBridge19
theorem q11EdgeS002G005082F02LogP3_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F02LogP3 := by
  have hBridge1 : q11EdgeS002G005082F02LogP3 = N3.frac (435395407712289341008079857140309407537339044437253220171928878161321) (50681435268701633957062368229328678151638065558750249774188350960056638889) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP2 = N3.frac (5744548441666496701331745872359647438911519281) (13695122992593857815598091684181128709862338017841) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (13695122992593857815598091684181128709862338017841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50681435268701633957062368229328678151638065558750249774188350960056638889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5744548441666496701331745872359647438911519281 : Int) * (75792799405131465966841 : Int) * (50681435268701633957062368229328678151638065558750249774188350960056638889 : Int) = (435395407712289341008079857140309407537339044437253220171928878161321 : Int) * 13695122992593857815598091684181128709862338017841 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP2 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (435395407712289341008079857140309407537339044437253220171928878161321) (50681435268701633957062368229328678151638065558750249774188350960056638889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50681435268701633957062368229328678151638065558750249774188350960056638889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50681435268701633957062368229328678151638065558750249774188350960056638889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435395407712289341008079857140309407537339044437253220171928878161321 : Int) * 50681435268701633957062368229328678151638065558750249774188350960056638889 = (435395407712289341008079857140309407537339044437253220171928878161321 : Int) * 50681435268701633957062368229328678151638065558750249774188350960056638889 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP2 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 2 q11EdgeS002G005082F02LogP2 q11EdgeS002G005082F02LogP3 q11EdgeS002G005082F02LogP2_exact hBridge19
theorem q11EdgeS002G005082F02LogP4_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F02LogP4 := by
  have hBridge1 : q11EdgeS002G005082F02LogP4 = N3.frac (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961) (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP3 = N3.frac (435395407712289341008079857140309407537339044437253220171928878161321) (50681435268701633957062368229328678151638065558750249774188350960056638889) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (50681435268701633957062368229328678151638065558750249774188350960056638889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435395407712289341008079857140309407537339044437253220171928878161321 : Int) * (75792799405131465966841 : Int) * (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 : Int) = (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961 : Int) * 50681435268701633957062368229328678151638065558750249774188350960056638889 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP3 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961) (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961 : Int) * 187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 = (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961 : Int) * 187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP3 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 3 q11EdgeS002G005082F02LogP3 q11EdgeS002G005082F02LogP4 q11EdgeS002G005082F02LogP3_exact hBridge19
theorem q11EdgeS002G005082F02LogP5_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F02LogP5 := by
  have hBridge1 : q11EdgeS002G005082F02LogP5 = N3.frac (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201) (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP4 = N3.frac (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961) (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32999836798652975654578064602629693833123821176162898595966667631755931057029371555634756961 : Int) * (75792799405131465966841 : Int) * (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 : Int) = (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201 : Int) * 187556393782272943713105310415852894040726669068451823618914408470901886494017945451551944834301281 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP4 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201) (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201 : Int) * 694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 = (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201 : Int) * 694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP4 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 4 q11EdgeS002G005082F02LogP4 q11EdgeS002G005082F02LogP5 q11EdgeS002G005082F02LogP4_exact hBridge19
theorem q11EdgeS002G005082F02LogP6_exact : (q11EdgeS002G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F02LogP6 := by
  have hBridge1 : q11EdgeS002G005082F02LogP6 = N3.frac (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041) (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321) := rfl
  have hBridge2 : q11EdgeS002G005082F02LogP5 = N3.frac (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201) (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649) := rfl
  have hBridge3 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hInt4 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge8 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge10 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge9.trans hBridge8
  have hInt11 : (694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2501150010882380713444113944031114160301414594102873179349650427126415489907654466740386437231896555750341919930201 : Int) * (75792799405131465966841 : Int) * (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 : Int) = (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041 : Int) * 694088489446053011633380015120694986425983620823103564499015108154151278482736563769951437479173109056331455645632976418649 * 3700692231541804100961529 := rfl
  have hBridge15 : (q11EdgeS002G005082F02LogP5 * (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041) (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041 : Int) * 2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 = (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041 : Int) * 2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 := rfl
  have hBridge19 : (q11EdgeS002G005082F02LogP5 * (q11EdgeS002G005082F02LogY ^ 2)) = q11EdgeS002G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02LogY ^ 2) 5 q11EdgeS002G005082F02LogP5 q11EdgeS002G005082F02LogP6 q11EdgeS002G005082F02LogP5_exact hBridge19
def q11EdgeS002G005082F02LogPositive : QI := ⟨((3493737640901 : Rat) / 1099511627776), ((3493737640951 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082F02LogPositive_exact : logPos q11EdgeS002G005082F02LogArgument q11EdgeS002G005082F02LogK = q11EdgeS002G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082F02LogArgument q11EdgeS002G005082F02LogK q11EdgeS002G005082F02LogDown q11EdgeS002G005082F02LogUp q11EdgeS002G005082F02LogY q11EdgeS002G005082F02LogH0 q11EdgeS002G005082F02LogP6 q11EdgeS002G005082F02LogPositive
    q11EdgeS002G005082F02LogDown_exact q11EdgeS002G005082F02LogUp_exact q11EdgeS002G005082F02LogY_exact q11EdgeS002G005082F02LogH0_exact q11EdgeS002G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02LogDown = N3.frac (824206706997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082F02LogUp = N3.frac (412103353499) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082F02LogY = N3.frac (-275304920779) (1923718334773) := rfl
  have hBridge7 : q11EdgeS002G005082F02LogH0 = N3.frac (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036) (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255) := rfl
  have hBridge8 : q11EdgeS002G005082F02LogP6 = N3.frac (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041) (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824206706997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824206706996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923718334773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923718334772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275304920779 : Int) * 1 < (0 : Int) * 1923718334773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275304920778 rfl
  have hBridge16 : q11EdgeS002G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082F02LogY) = N3.frac (275304920779) (1923718334773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275304920779) (1923718334773))
  have hInt18 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275304920779 : Int) * (345948598795434857569458979562248996197471451257046451264476719992423904017683332945586108498461878067127993178832795099670036 : Int) * (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) = (-95241351584983248290015052858275139997217150128435333230889847774404028375774209791693264317891945984622229806151815034601798670020078044 : Int) * 1923718334773 * 343573802275796240758523107484744018280861892307436264427012478536304882848954599066125961552190688982884070544588323327231255 := rfl
  have hBridge22 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0) = N3.frac (-95241351584983248290015052858275139997217150128435333230889847774404028375774209791693264317891945984622229806151815034601798670020078044) (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95241351584983248290015052858275139997217150128435333230889847774404028375774209791693264317891945984622229806151815034601798670020078044 : Int) * (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) = (-190482703169966496580030105716550279994434300256870666461779695548808056751548419583386528635783891969244459612303630069203597340040156088 : Int) * 1 * 660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) = N3.frac (-190482703169966496580030105716550279994434300256870666461779695548808056751548419583386528635783891969244459612303630069203597340040156088) (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4941278075321276147499674353689339715243750398742224108941562647911247565416986314247245058990157399353335771878911363108415150747170008723878549181851571504133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275304920779 : Int) * (189569161056950664567305544689938414437052750852649034146196364979604189192253199797417741921576336298408719037858112553050361081700465041 : Int) * (4941278075321276147499674353689339715243750398742224108941562647911247565416986314247245058990157399353335771878911363108415150747170008723878549181851571504133 : Int) = (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 1923718334773 * 2568607880895593863777866503916705358860574833167338188347905108814291165508816761793636730045156500041148850093094398915497979750236174843747154321 := rfl
  have hBridge32 : ((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) = N3.frac (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939) (4941278075321276147499674353689339715243750398742224108941562647911247565416986314247245058990157399353335771878911363108415150747170008723878549181851571504133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923718334773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275304920779 : Int) * (-275304920779 : Int) * (3700692231541804100961529 : Int) = (75792799405131465966841 : Int) * 1923718334773 * 1923718334773 := rfl
  have hBridge37 : (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) = N3.frac (75792799405131465966841) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082F02LogY ^ 2) = (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogY) := pow_two q11EdgeS002G005082F02LogY
  have hBridge39 : (q11EdgeS002G005082F02LogY ^ 2) = N3.frac (75792799405131465966841) (3700692231541804100961529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3700692231541804100961529 - (75792799405131465966841 : Int) * 1) * (3700692231541804100961529 : Int) = (3624899432136672634994688 : Int) * 1 * 3700692231541804100961529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2)) = N3.frac (3624899432136672634994688) (3700692231541804100961529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4941278075321276147499674353689339715243750398742224108941562647911247565416986314247245058990157399353335771878911363108415150747170008723878549181851571504133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3700692231541804100961529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4840077198691833323699252654307240908184691955511768751215234368746883118175497956125141733855103651868444858296809635089208864909455031094248179075543283531776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3624899432136672634994688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 3700692231541804100961529 * (4840077198691833323699252654307240908184691955511768751215234368746883118175497956125141733855103651868444858296809635089208864909455031094248179075543283531776 : Int) = (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 4941278075321276147499674353689339715243750398742224108941562647911247565416986314247245058990157399353335771878911363108415150747170008723878549181851571504133 * (3624899432136672634994688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))) = N3.frac (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939) (4840077198691833323699252654307240908184691955511768751215234368746883118175497956125141733855103651868444858296809635089208864909455031094248179075543283531776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4840077198691833323699252654307240908184691955511768751215234368746883118175497956125141733855103651868444858296809635089208864909455031094248179075543283531776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * (2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 : Int) = (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 1 * 4840077198691833323699252654307240908184691955511768751215234368746883118175497956125141733855103651868444858296809635089208864909455031094248179075543283531776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2)))) = N3.frac (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939) (2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G005082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412103353499 : Int) * 1099511627776 - (824206706997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824206706997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824206706997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824206706997 : Int) = (1 : Int) * 1099511627776 * (824206706997 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) / q11EdgeS002G005082F02LogDown) = N3.frac (1) (824206706997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-190482703169966496580030105716550279994434300256870666461779695548808056751548419583386528635783891969244459612303630069203597340040156088 : Int) * 2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 - (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115) * (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) = (-115080107100722892585564574042458120765074943004940099949849860886335112599809808332468365990736259257832657962357532303852303745484733153178025667876787152988359 : Int) * 660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 * 2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) = N3.frac (-115080107100722892585564574042458120765074943004940099949849860886335112599809808332468365990736259257832657962357532303852303745484733153178025667876787152988359) (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-115080107100722892585564574042458120765074943004940099949849860886335112599809808332468365990736259257832657962357532303852303745484733153178025667876787152988359 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) * (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Int) = (24200636134817841171826649287329876116624188312485711556545110283817788104854462644192730856736715548703065573082907742723728778035884162168779238956348559344359026505103970709 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogK : Rat) * L2.lo)) = N3.frac (24200636134817841171826649287329876116624188312485711556545110283817788104854462644192730856736715548703065573082907742723728778035884162168779238956348559344359026505103970709) (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-190482703169966496580030105716550279994434300256870666461779695548808056751548419583386528635783891969244459612303630069203597340040156088 : Int) * 2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 + (52189322866925294616013455294350939304981677455732567047909456164887701256349795170737350288488640495434474498480396778259995092394891274719963986939 : Int) * 660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115) * (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) = (-115080107083500416039479226819173680517939133034296146389458113760524992065396866917872933584392933662631406598864155719353772808658934772687711547219199037298489 : Int) * 660939222785622701954639462737393055349432309684854949168364142209151833658819789399367695669443694540309301286943308597881420633278930115 * 2420038599345916661849626327153620454092345977755884375607617184373441559087748978062570866927551825934222429148404817544604432454727515547124089537771641765888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) = N3.frac (-115080107083500416039479226819173680517939133034296146389458113760524992065396866917872933584392933662631406598864155719353772808658934772687711547219199037298489) (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824206706997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-115080107083500416039479226819173680517939133034296146389458113760524992065396866917872933584392933662631406598864155719353772808658934772687711547219199037298489 : Int) * 824206706997 + (1 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) * (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) = (-115080107083015942465675210601763063896212734944222831467258698964035286868407870597025904162751906806357633117125225850084092642731009641337362301081207439382329 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 * 824206706997 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) / q11EdgeS002G005082F02LogDown)) = N3.frac (-115080107083015942465675210601763063896212734944222831467258698964035286868407870597025904162751906806357633117125225850084092642731009641337362301081207439382329) (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115080107083015942465675210601763063896212734944222831467258698964035286868407870597025904162751906806357633117125225850084092642731009641337362301081207439382329 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520) * (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Int) = (24200636135155574442889231213392563763774001960339925373325531490367402636205136737678573582761948728908918955392774394452624816221025868374432658900553460351675756505955823211 : Int) * 399306368892076249205188343980347374925237086329720921975256835421617857249478581380324193043046051279146700809486794894859731355030040065275474773732320891371520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) / q11EdgeS002G005082F02LogDown)) + ((q11EdgeS002G005082F02LogK : Rat) * L2.hi)) = N3.frac (24200636135155574442889231213392563763774001960339925373325531490367402636205136737678573582761948728908918955392774394452624816221025868374432658900553460351675756505955823211) (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493737640901 : Int) * 7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 ≤ (24200636134817841171826649287329876116624188312485711556545110283817788104854462644192730856736715548703065573082907742723728778035884162168779238956348559344359026505103970709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1980310580341459135582535920152132991771259782730663273586827710042599500429050191555741540240584166842212352541195972050763568686866404056685526138445445585595206373614813184 rfl
  have hInt115 : (24200636134817841171826649287329876116624188312485711556545110283817788104854462644192730856736715548703065573082907742723728778035884162168779238956348559344359026505103970709 : Int) * 1099511627776 < ((3493737640901 : Int)+1) * 7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5635853987454795007277654356572632307553483227403479067555003409907081919887237447686892146646127931835359913264750280674069564152909445577017224520206304814404793626385186815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogK : Rat) * L2.lo))) = N3.frac (3493737640901) 1099511627776 := root129_rdn_cert (3493737640901 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493737640951 : Int)-1) * 7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 < (24200636135155574442889231213392563763774001960339925373325531490367402636205136737678573582761948728908918955392774394452624816221025868374432658900553460351675756505955823211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129905378457496825976185895777764212105935515148432937913688703231266308423089571800023300894686478357896395987197188956550306941802148559284548496269565219709417472693108735 rfl
  have hInt119 : (24200636135155574442889231213392563763774001960339925373325531490367402636205136737678573582761948728908918955392774394452624816221025868374432658900553460351675756505955823211 : Int) * 1099511627776 ≤ (3493737640951 : Int) * 7616164567796254142860190276724765299324743010134142341141831119949681420316287639242633686886712098677572265805946252724833132839775849633702750658651750400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7486259189338757316884004380947001087218807494985709403228142416718415111893198067442610385992025620319675869818749063768282825897973701074418202162382185180290582527306891264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) / q11EdgeS002G005082F02LogDown)) + ((q11EdgeS002G005082F02LogK : Rat) * L2.hi))) = N3.frac (3493737640951) 1099511627776 := root129_rup_cert (3493737640951 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082F02LogPositive.lo = N3.frac (3493737640901) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082F02LogPositive.hi = N3.frac (3493737640951) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493737640901 : Int) * 1099511627776 = (3493737640901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogK : Rat) * L2.lo))) = q11EdgeS002G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493737640951 : Int) * 1099511627776 = (3493737640951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082F02LogY * q11EdgeS002G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F02LogY) * q11EdgeS002G005082F02LogP6) / ((1 : Rat) - (q11EdgeS002G005082F02LogY ^ 2))))) + ((q11EdgeS002G005082F02LogUp - q11EdgeS002G005082F02LogDown) / q11EdgeS002G005082F02LogDown)) + ((q11EdgeS002G005082F02LogK : Rat) * L2.hi))) = q11EdgeS002G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082F02LogValue : QI := ⟨((3493737640901 : Rat) / 1099511627776), ((3493737640951 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082F02LogValue_exact : logI q11EdgeS002G005082F02LogArgument = q11EdgeS002G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082F02LogArgument q11EdgeS002G005082F02LogK q11EdgeS002G005082F02LogPositive q11EdgeS002G005082F02LogValue q11EdgeS002G005082F02LogK_exact q11EdgeS002G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02LogArgument = N3.frac (967797008679537187866068153540951503960921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (967797008679537187866068153540951503960921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967797008679537187866068153540951503960920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F02LogPositive.lo = N3.frac (3493737640901) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082F02LogPositive.hi = N3.frac (3493737640951) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082F02LogValue.lo = N3.frac (3493737640901) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082F02LogValue.hi = N3.frac (3493737640951) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3493737640901 : Int) * 1099511627776 = (3493737640901 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082F02LogPositive.lo = q11EdgeS002G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3493737640951 : Int) * 1099511627776 = (3493737640951 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082F02LogPositive.hi = q11EdgeS002G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082F02AtanMagnitude : Rat := ((983306839364431863589 : Rat) / 30077705010000000000)
def q11EdgeS002G005082F02AtanReduced : Rat := ((30077705010000000000 : Rat) / 983306839364431863589)
def q11EdgeS002G005082F02AtanRatio : Rat := ((30077705010000000000 : Rat) / 983306839364431863589)
def q11EdgeS002G005082F02AtanDown : Rat := ((2102013397 : Rat) / 68719476736)
def q11EdgeS002G005082F02AtanUp : Rat := ((33632214353 : Rat) / 1099511627776)
def q11EdgeS002G005082F02AtanIndex : Nat := 0
theorem q11EdgeS002G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082F02AtanArgument = q11EdgeS002G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082F02AtanArgument = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (983306839364431863589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983306839364431863589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082F02AtanMagnitude = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983306839364431863589 : Int) * 30077705010000000000 = (983306839364431863589 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082F02AtanArgument = q11EdgeS002G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082F02AtanMagnitude = q11EdgeS002G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G005082F02AtanMagnitude = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (983306839364431863589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953229134354431863588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (983306839364431863589 : Int) = (30077705010000000000 : Int) * 1 * (983306839364431863589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082F02AtanMagnitude) = N3.frac (30077705010000000000) (983306839364431863589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082F02AtanReduced = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hInt14 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 983306839364431863589 = (30077705010000000000 : Int) * 983306839364431863589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082F02AtanMagnitude) = q11EdgeS002G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082F02AtanIndex_exact : atIdx q11EdgeS002G005082F02AtanReduced = q11EdgeS002G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G005082F02AtanReduced = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (983306839364431863589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983306839364431863588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 983306839364431863589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742685199284431863588 rfl
  have hBridge13 : q11EdgeS002G005082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082F02AtanIndex]
theorem q11EdgeS002G005082F02AtanRatio_exact : (q11EdgeS002G005082F02AtanReduced - (q11EdgeS002G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082F02AtanReduced * ((q11EdgeS002G005082F02AtanIndex : Rat) / 4)) = q11EdgeS002G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G005082F02AtanReduced = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 983306839364431863589) * (983306839364431863589 : Int) = (30077705010000000000 : Int) * 983306839364431863589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082F02AtanReduced - ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (983306839364431863589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 983306839364431863589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082F02AtanReduced * ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082F02AtanReduced * ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (983306839364431863589 : Int) = (30077705010000000000 : Int) * 983306839364431863589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F02AtanReduced - ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F02AtanReduced * ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (983306839364431863589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082F02AtanRatio = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hInt35 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (983306839364431863589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 983306839364431863589 = (30077705010000000000 : Int) * 983306839364431863589 := rfl
  have hBridge38 : ((q11EdgeS002G005082F02AtanReduced - ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F02AtanReduced * ((q11EdgeS002G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082F02AtanDown_exact : rdn q11EdgeS002G005082F02AtanRatio = q11EdgeS002G005082F02AtanDown := by
  have hBridge1 : q11EdgeS002G005082F02AtanRatio = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hInt2 : 0 < (983306839364431863589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33632214352 : Int) * 983306839364431863589 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19246476835927970672 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((33632214352 : Int)+1) * 983306839364431863589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 964060362528503892916 rfl
  have hBridge5 : (rdn q11EdgeS002G005082F02AtanRatio) = N3.frac (33632214352) 1099511627776 := root129_rdn_cert (33632214352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33632214352 : Int) * 68719476736 = (2102013397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082F02AtanRatio) = q11EdgeS002G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082F02AtanUp_exact : rup q11EdgeS002G005082F02AtanRatio = q11EdgeS002G005082F02AtanUp := by
  have hBridge1 : q11EdgeS002G005082F02AtanRatio = N3.frac (30077705010000000000) (983306839364431863589) := rfl
  have hInt2 : 0 < (983306839364431863589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33632214353 : Int)-1) * 983306839364431863589 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19246476835927970671 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (33632214353 : Int) * 983306839364431863589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964060362528503892917 rfl
  have hBridge5 : (rup q11EdgeS002G005082F02AtanRatio) = N3.frac (33632214353) 1099511627776 := root129_rup_cert (33632214353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F02AtanUp = N3.frac (33632214353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33632214353 : Int) * 1099511627776 = (33632214353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082F02AtanRatio) = q11EdgeS002G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082F02AtanH0 : Rat := ((739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623 : Rat) / (315 * 2 ^ 360))
def q11EdgeS002G005082F02AtanH1 : Rat := ((52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113 : Rat) / (315 * 2 ^ 288))
def q11EdgeS002G005082F02AtanH2 : Rat := ((6630243526330448985492865141664240299368133751169443657098344566663 : Rat) / (315 * 2 ^ 216))
def q11EdgeS002G005082F02AtanH3 : Rat := ((200560759476641559641659959213075380782963469 : Rat) / (63 * 2 ^ 144))
def q11EdgeS002G005082F02AtanH4 : Rat := ((4718751378970508184925 : Rat) / (9 * 2 ^ 72))
def q11EdgeS002G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F02AtanP1 : Rat := ((4418460321167479609 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G005082F02AtanP2 : Rat := ((19522791609731427054914238397430792881 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G005082F02AtanP3 : Rat := ((86260680086019697414230750415151644863602270597269863529 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G005082F02AtanP4 : Rat := ((381139392236999804822085536736635497143016274917004829543114486020320280161 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G005082F02AtanP5 : Rat := ((1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G005082F02AtanP6 : Rat := ((7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G005082F02AtanH6_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 6 0 = q11EdgeS002G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082F02AtanH5_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 5 1 = q11EdgeS002G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4418460321167479609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH6)) = q11EdgeS002G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 5 0 q11EdgeS002G005082F02AtanH6 q11EdgeS002G005082F02AtanH5 q11EdgeS002G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93025e2bc0a036b7 : q11EdgeS002G005082F02AtanH4 = N3.frac (4718751378970508184925) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanH4_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 4 2 = q11EdgeS002G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH4 = N3.frac (4718751378970508184925) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_93025e2bc0a036b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4418460321167479609 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-401678211015225419 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH5) = N3.frac (-401678211015225419) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-401678211015225419 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4718751378970508184925 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH5)) = N3.frac (4718751378970508184925) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4718751378970508184925 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4718751378970508184925 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH5)) = q11EdgeS002G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 4 1 q11EdgeS002G005082F02AtanH5 q11EdgeS002G005082F02AtanH4 q11EdgeS002G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_591f2e1df5591a51 : q11EdgeS002G005082F02AtanH3 = N3.frac (200560759476641559641659959213075380782963469) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanH3_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 3 3 = q11EdgeS002G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH3 = N3.frac (200560759476641559641659959213075380782963469) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_591f2e1df5591a51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH4 = N3.frac (4718751378970508184925) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_93025e2bc0a036b7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4418460321167479609 : Int) * (4718751378970508184925 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-20849615733435518880215034394267538694325 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH4) = N3.frac (-20849615733435518880215034394267538694325) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-20849615733435518880215034394267538694325 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200560759476641559641659959213075380782963469 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH4)) = N3.frac (200560759476641559641659959213075380782963469) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200560759476641559641659959213075380782963469 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200560759476641559641659959213075380782963469 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH4)) = q11EdgeS002G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 3 2 q11EdgeS002G005082F02AtanH4 q11EdgeS002G005082F02AtanH3 q11EdgeS002G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b021af335ab02f1f : q11EdgeS002G005082F02AtanH2 = N3.frac (6630243526330448985492865141664240299368133751169443657098344566663) (((315 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanH2_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 2 4 = q11EdgeS002G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH2 = N3.frac (6630243526330448985492865141664240299368133751169443657098344566663) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b021af335ab02f1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH3 = N3.frac (200560759476641559641659959213075380782963469) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_591f2e1df5591a51
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4418460321167479609 : Int) * (200560759476641559641659959213075380782963469 : Int) * (((63 * 2 ^ 216 : Nat) : Int) : Int) = (-886169757730755295194120481399387344451451813030070384649403621 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH3) = N3.frac (-886169757730755295194120481399387344451451813030070384649403621) (((63 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 216 : Nat) : Int) + (-886169757730755295194120481399387344451451813030070384649403621 : Int) * 5) * (((315 * 2 ^ 216 : Nat) : Int) : Int) = (6630243526330448985492865141664240299368133751169443657098344566663 : Int) * 5 * ((63 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH3)) = N3.frac (6630243526330448985492865141664240299368133751169443657098344566663) (((315 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (6630243526330448985492865141664240299368133751169443657098344566663 : Int) * ((315 * 2 ^ 216 : Nat) : Int) = (6630243526330448985492865141664240299368133751169443657098344566663 : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH3)) = q11EdgeS002G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 2 3 q11EdgeS002G005082F02AtanH3 q11EdgeS002G005082F02AtanH2 q11EdgeS002G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bac0f9efcb47eef : q11EdgeS002G005082F02AtanH1 = N3.frac (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113) (((315 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanH1_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 1 5 = q11EdgeS002G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH1 = N3.frac (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5bac0f9efcb47eef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH2 = N3.frac (6630243526330448985492865141664240299368133751169443657098344566663) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b021af335ab02f1f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4418460321167479609 : Int) * (6630243526330448985492865141664240299368133751169443657098344566663 : Int) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (-29295467940768638169879534057932281393582916925983292134239727179024765701394993674767 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH2) = N3.frac (-29295467940768638169879534057932281393582916925983292134239727179024765701394993674767) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 288 : Nat) : Int) + (-29295467940768638169879534057932281393582916925983292134239727179024765701394993674767 : Int) * 3) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113 : Int) * 3 * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH2)) = N3.frac (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113 : Int) * ((315 * 2 ^ 288 : Nat) : Int) = (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113 : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH2)) = q11EdgeS002G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 1 4 q11EdgeS002G005082F02AtanH2 q11EdgeS002G005082F02AtanH1 q11EdgeS002G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7eda1e45bcceae69 : q11EdgeS002G005082F02AtanH0 = N3.frac (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623) (((315 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanH0_exact : hsum (-q11EdgeS002G005082F02AtanDown ^ 2) 0 6 = q11EdgeS002G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge8 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (-4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F02AtanH0 = N3.frac (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7eda1e45bcceae69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F02AtanH1 = N3.frac (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_5bac0f9efcb47eef
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4418460321167479609 : Int) * (52189644355086828788145256521358255929154312916795527039114477846602722420614609437296113 : Int) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (-230597872758793488740579330370476454246133099560815506720578499743307474122050910160945081146278336022459817 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH1) = N3.frac (-230597872758793488740579330370476454246133099560815506720578499743307474122050910160945081146278336022459817) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 360 : Nat) : Int) + (-230597872758793488740579330370476454246133099560815506720578499743307474122050910160945081146278336022459817 : Int) * 1) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623 : Int) * 1 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH1)) = N3.frac (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623 : Int) * ((315 * 2 ^ 360 : Nat) : Int) = (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623 : Int) * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F02AtanDown ^ 2)) * q11EdgeS002G005082F02AtanH1)) = q11EdgeS002G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F02AtanDown ^ 2) 0 5 q11EdgeS002G005082F02AtanH1 q11EdgeS002G005082F02AtanH0 q11EdgeS002G005082F02AtanH1_exact hBridge33
theorem q11EdgeS002G005082F02AtanP0_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1c0cb921831d88c : q11EdgeS002G005082F02AtanP1 = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP1_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP1 = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c1c0cb921831d88c
  have hBridge2 : q11EdgeS002G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP0 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4418460321167479609 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (4418460321167479609 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP0 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 0 q11EdgeS002G005082F02AtanP0 q11EdgeS002G005082F02AtanP1 q11EdgeS002G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_825b32cc6f47046a : q11EdgeS002G005082F02AtanP2 = N3.frac (19522791609731427054914238397430792881) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP2_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP2 = N3.frac (19522791609731427054914238397430792881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_825b32cc6f47046a
  have hBridge2 : q11EdgeS002G005082F02AtanP1 = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c1c0cb921831d88c
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4418460321167479609 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (19522791609731427054914238397430792881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP1 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (19522791609731427054914238397430792881) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19522791609731427054914238397430792881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (19522791609731427054914238397430792881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP1 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 1 q11EdgeS002G005082F02AtanP1 q11EdgeS002G005082F02AtanP2 q11EdgeS002G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97f15c4a88917c90 : q11EdgeS002G005082F02AtanP3 = N3.frac (86260680086019697414230750415151644863602270597269863529) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP3_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP3 = N3.frac (86260680086019697414230750415151644863602270597269863529) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_97f15c4a88917c90
  have hBridge2 : q11EdgeS002G005082F02AtanP2 = N3.frac (19522791609731427054914238397430792881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_825b32cc6f47046a
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19522791609731427054914238397430792881 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (86260680086019697414230750415151644863602270597269863529 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP2 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (86260680086019697414230750415151644863602270597269863529) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86260680086019697414230750415151644863602270597269863529 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (86260680086019697414230750415151644863602270597269863529 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP2 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 2 q11EdgeS002G005082F02AtanP2 q11EdgeS002G005082F02AtanP3 q11EdgeS002G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85f4c2fda9dabd38 : q11EdgeS002G005082F02AtanP4 = N3.frac (381139392236999804822085536736635497143016274917004829543114486020320280161) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP4_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP4 = N3.frac (381139392236999804822085536736635497143016274917004829543114486020320280161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_85f4c2fda9dabd38
  have hBridge2 : q11EdgeS002G005082F02AtanP3 = N3.frac (86260680086019697414230750415151644863602270597269863529) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_97f15c4a88917c90
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86260680086019697414230750415151644863602270597269863529 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (381139392236999804822085536736635497143016274917004829543114486020320280161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP3 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (381139392236999804822085536736635497143016274917004829543114486020320280161) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (381139392236999804822085536736635497143016274917004829543114486020320280161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (381139392236999804822085536736635497143016274917004829543114486020320280161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP3 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 3 q11EdgeS002G005082F02AtanP3 q11EdgeS002G005082F02AtanP4 q11EdgeS002G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4268c22d38a80961 : q11EdgeS002G005082F02AtanP5 = N3.frac (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP5_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP5 = N3.frac (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4268c22d38a80961
  have hBridge2 : q11EdgeS002G005082F02AtanP4 = N3.frac (381139392236999804822085536736635497143016274917004829543114486020320280161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_85f4c2fda9dabd38
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (381139392236999804822085536736635497143016274917004829543114486020320280161 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP4 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP4 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 4 q11EdgeS002G005082F02AtanP4 q11EdgeS002G005082F02AtanP5 q11EdgeS002G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03c2a702bca6fec9 : q11EdgeS002G005082F02AtanP6 = N3.frac (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanP6_exact : (q11EdgeS002G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G005082F02AtanP6 = N3.frac (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_03c2a702bca6fec9
  have hBridge2 : q11EdgeS002G005082F02AtanP5 = N3.frac (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4268c22d38a80961
  have hBridge3 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2102013397 : Int) * (2102013397 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4418460321167479609 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F02AtanDown ^ 2) = (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanDown) := pow_two q11EdgeS002G005082F02AtanDown
  have hBridge10 : (q11EdgeS002G005082F02AtanDown ^ 2) = N3.frac (4418460321167479609) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1684049281433072142077479771183490971423733122015046390305356391544086820363901198257134737049 : Int) * (4418460321167479609 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F02AtanP5 * (q11EdgeS002G005082F02AtanDown ^ 2)) = N3.frac (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F02AtanP5 * (q11EdgeS002G005082F02AtanDown ^ 2)) = q11EdgeS002G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F02AtanDown ^ 2) 5 q11EdgeS002G005082F02AtanP5 q11EdgeS002G005082F02AtanP6 q11EdgeS002G005082F02AtanP5_exact hBridge19
def q11EdgeS002G005082F02AtanSeries : QI := ⟨((95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Rat) / (4095 * 2 ^ 468)), ((95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS002G005082F02AtanShifted : QI := ⟨((95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Rat) / (4095 * 2 ^ 468)), ((95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS002G005082F02AtanPositive : QI := ⟨((91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Rat) / (78105926513671875 * 2 ^ 468)), ((91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Rat) / (78105926513671875 * 2 ^ 468))⟩
def q11EdgeS002G005082F02AtanValue : QI := ⟨((105842943451 : Rat) / 68719476736), ((846743547609 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bc43639ea81c9796 : q11EdgeS002G005082F02AtanSeries.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28e165451102ac44 : q11EdgeS002G005082F02AtanSeries.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanSeries_exact : atser q11EdgeS002G005082F02AtanRatio = q11EdgeS002G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082F02AtanRatio q11EdgeS002G005082F02AtanDown q11EdgeS002G005082F02AtanUp q11EdgeS002G005082F02AtanH0 q11EdgeS002G005082F02AtanP6 q11EdgeS002G005082F02AtanSeries
    q11EdgeS002G005082F02AtanDown_exact q11EdgeS002G005082F02AtanUp_exact q11EdgeS002G005082F02AtanH0_exact q11EdgeS002G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02AtanDown = N3.frac (2102013397) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G005082F02AtanUp = N3.frac (33632214353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F02AtanH0 = N3.frac (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7eda1e45bcceae69
  have hBridge7 : q11EdgeS002G005082F02AtanP6 = N3.frac (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_03c2a702bca6fec9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2102013397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102013397 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (2102013397 : Int) * (739560315700998673296445808658270687169093869806559943766076077532902535436979608780904239410055863119037057623 : Int) * (((315 * 2 ^ 396 : Nat) : Int) : Int) = (1554565691493048657548355242284183579281831318683962800279858549095371837783798386873279549014032800794614100863006975331 : Int) * 68719476736 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) = N3.frac (1554565691493048657548355242284183579281831318683962800279858549095371837783798386873279549014032800794614100863006975331) (((315 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2102013397 : Int) * (7440904928902635192090960758678342827280730212466011037133925551366490017018406792200103601200511539950284333841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) = N3.frac (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat)) = N3.frac (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((1554565691493048657548355242284183579281831318683962800279858549095371837783798386873279549014032800794614100863006975331 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) - ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat))) = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((1554565691493048657548355242284183579281831318683962800279858549095371837783798386873279549014032800794614100863006975331 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (15640881846356671682378867957343160636702951986546211607205375992172973672639449072800412874511420540228598383693002467877 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (95435975920035999686923965974894130211592530360216927846768288881288214736195115021745991052307619428276537598938718371192346600986555016715143 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) + ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat))) = N3.frac (95435975920035999686923965974894130211592530360216927846768288881288214736195115021745991052307619428276537598938718371192346600986555016715143) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33632214353 : Int) * 68719476736 - (2102013397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G005082F02AtanUp - q11EdgeS002G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((95435975920035999686923965974894130211592530360216927846768288881288214736195115021745991052307619428276537598938718371192346600986555016715143 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 468 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) + ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F02AtanUp - q11EdgeS002G005082F02AtanDown)) = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082F02AtanSeries.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc43639ea81c9796
  have hBridge52 : q11EdgeS002G005082F02AtanSeries.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28e165451102ac44
  have hInt53 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) - ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat))) = q11EdgeS002G005082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanH0) + ((q11EdgeS002G005082F02AtanDown * q11EdgeS002G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F02AtanUp - q11EdgeS002G005082F02AtanDown)) = q11EdgeS002G005082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d28afc54cfbb397 : q11EdgeS002G005082F02AtanShifted.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e970e010e1973fec : q11EdgeS002G005082F02AtanShifted.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanShifted_exact : atanS q11EdgeS002G005082F02AtanReduced = q11EdgeS002G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082F02AtanReduced q11EdgeS002G005082F02AtanRatio q11EdgeS002G005082F02AtanIndex q11EdgeS002G005082F02AtanSeries q11EdgeS002G005082F02AtanShifted
    q11EdgeS002G005082F02AtanIndex_exact q11EdgeS002G005082F02AtanRatio_exact q11EdgeS002G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02AtanSeries.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc43639ea81c9796
  have hBridge5 : q11EdgeS002G005082F02AtanSeries.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28e165451102ac44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * 1) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * 1 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082F02AtanSeries.lo) = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * 1) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * 1 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082F02AtanSeries.hi) = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082F02AtanShifted.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d28afc54cfbb397
  have hBridge17 : q11EdgeS002G005082F02AtanShifted.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e970e010e1973fec
  have hInt18 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082F02AtanSeries.lo) = q11EdgeS002G005082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082F02AtanSeries.hi) = q11EdgeS002G005082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9ccbbf08be8ab03 : q11EdgeS002G005082F02AtanPositive.lo = N3.frac (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72bb430fb0e906cf : q11EdgeS002G005082F02AtanPositive.hi = N3.frac (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F02AtanPositive_exact : atanP q11EdgeS002G005082F02AtanMagnitude = q11EdgeS002G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082F02AtanMagnitude q11EdgeS002G005082F02AtanReduced q11EdgeS002G005082F02AtanShifted q11EdgeS002G005082F02AtanPositive
    q11EdgeS002G005082F02AtanReduced_exact q11EdgeS002G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02AtanMagnitude = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (983306839364431863589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953229134354431863588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082F02AtanShifted.lo = N3.frac (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d28afc54cfbb397
  have hBridge24 : q11EdgeS002G005082F02AtanShifted.hi = N3.frac (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e970e010e1973fec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) - (95435975922874520286280150187387531732609012301609980302684281100118993206849333585612000283894793226525650492015922623414083507646467310787463 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Int) * 100000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F02AtanShifted.hi) = N3.frac (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) - (95435975920035999677070210411689427051693843547090736645645429129764101423655728146677017638544766512412277487996523430848329619259963461952633 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) = (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Int) * 200000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F02AtanShifted.lo) = N3.frac (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082F02AtanPositive.lo = N3.frac (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9ccbbf08be8ab03
  have hBridge46 : q11EdgeS002G005082F02AtanPositive.hi = N3.frac (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72bb430fb0e906cf
  have hInt47 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F02AtanShifted.hi) = q11EdgeS002G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) = (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F02AtanShifted.lo) = q11EdgeS002G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082F02AtanValue_exact : atanI q11EdgeS002G005082F02AtanArgument = q11EdgeS002G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082F02AtanArgument q11EdgeS002G005082F02AtanMagnitude q11EdgeS002G005082F02AtanPositive q11EdgeS002G005082F02AtanValue
    q11EdgeS002G005082F02AtanMagnitude_exact q11EdgeS002G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02AtanArgument = N3.frac (983306839364431863589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (983306839364431863589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983306839364431863589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F02AtanPositive.lo = N3.frac (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9ccbbf08be8ab03
  have hBridge10 : q11EdgeS002G005082F02AtanPositive.hi = N3.frac (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179) (((78105926513671875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_72bb430fb0e906cf
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1693487095216 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) ≤ (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23010303265978742230588723776344928557223194981519273310025953016441978742187580333909449531280362062395663207259360091657478591140973275049801773281781481472 rfl
  have hInt13 : (91686210718452090044462646052013649417153082349405088394473628912983005675338768517512927639464727641412452247803137920753404224667699530448292982125576419797 : Int) * 1099511627776 < ((1693487095216 : Int)+1) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36517788253831462105400896089682642806340032458772075827028094296452378954299709586505597522176873957030787312293839881099005282242567051350198226718218518527 rfl
  have hBridge14 : (rdn q11EdgeS002G005082F02AtanPositive.lo) = N3.frac (1693487095216) 1099511627776 := root129_rdn_cert (1693487095216 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1693487095218 : Int)-1) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) < (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23010303799886118126173517788419037826112586443928389538163181519495123771881027784059064201837939660574113563209695947595627005049649176660951298510793211903 rfl
  have hInt17 : (91686210718506230528792153341882332867591940985587476229491191219662972167254995889066851458994031971151272421043816572022216048195689068688594223208802715179 : Int) * 1099511627776 ≤ (1693487095218 : Int) * ((78105926513671875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36517787719924086209816102077608533537450640996362959598890865793399233924606262136355982851619296358852336956343504025160856868333891149739048701489206788096 rfl
  have hBridge18 : (rup q11EdgeS002G005082F02AtanPositive.hi) = N3.frac (1693487095218) 1099511627776 := root129_rup_cert (1693487095218 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082F02AtanValue.lo = N3.frac (105842943451) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G005082F02AtanValue.hi = N3.frac (846743547609) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693487095216 : Int) * 68719476736 = (105842943451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082F02AtanPositive.lo) = q11EdgeS002G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693487095218 : Int) * 549755813888 = (846743547609 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082F02AtanPositive.hi) = q11EdgeS002G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082F02 : EV := ⟨⟨((1711336762717 : Rat) / 549755813888), ((1711336762779 : Rat) / 549755813888)⟩, ⟨((3493737640901 : Rat) / 2199023255552), ((3493737640951 : Rat) / 2199023255552)⟩, ⟨((105842943451 : Rat) / 68719476736), ((846743547609 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082F02AtU_exact : edge q11EdgeS002G005082F02U q11EdgeS002G005082Y = q11EdgeS002G005082F02 := by
  refine q11Edge082_exact q11EdgeS002G005082F02U q11EdgeS002G005082Y q11EdgeS002G005082F02LogArgument q11EdgeS002G005082F02AtanArgument q11EdgeS002G005082F02LogValue q11EdgeS002G005082F02AtanValue q11EdgeS002G005082F02
    q11EdgeS002G005082F02LogArgument_exact q11EdgeS002G005082F02AtanArgument_exact q11EdgeS002G005082F02LogValue_exact q11EdgeS002G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F02U = N3.frac (983306839364431863589) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (983306839364431863589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983306839364431863589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082F02LogValue.lo = N3.frac (3493737640901) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082F02LogValue.hi = N3.frac (3493737640951) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3493737640901 : Int) * (2199023255552 : Int) = (3493737640901 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) = N3.frac (3493737640901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3493737640951 : Int) * (2199023255552 : Int) = (3493737640951 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) = N3.frac (3493737640951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082F02AtanValue.lo = N3.frac (105842943451) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G005082F02AtanValue.hi = N3.frac (846743547609) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3493737640901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294714385349 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (1294714385349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (983306839364431863589 : Int) * (1294714385349 : Int) * (441701436750732753095737999360000 : Int) = (1273101510137188278079222748157561 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (1273101510137188278079222748157561) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (105842943451 : Int) * (21567452966344372709752832 : Int) = (4974238797670764671109375 : Int) * 40172511649028161 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.lo) = N3.frac (4974238797670764671109375) (21567452966344372709752832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1273101510137188278079222748157561 : Int) * 21567452966344372709752832 + (4974238797670764671109375 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (1374973920713485538543542748157561 : Int) * 441701436750732753095737999360000 * 21567452966344372709752832 := rfl
  have hBridge57 : ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.lo)) = N3.frac (1374973920713485538543542748157561) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3493737640951 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294714385399 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (1294714385399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (983306839364431863589 : Int) * (1294714385399 : Int) * (441701436750732753095737999360000 : Int) = (1273101510186353620047444341337011 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (1273101510186353620047444341337011) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (846743547609 : Int) * (172539623730754981678022656 : Int) = (39793910381413113782953125 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.hi) = N3.frac (39793910381413113782953125) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1273101510186353620047444341337011 : Int) * 172539623730754981678022656 + (39793910381413113782953125 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (1374973920762771191331804341337011 : Int) * 441701436750732753095737999360000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.hi)) = N3.frac (1374973920762771191331804341337011) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3422673525434 : Int) * 441701436750732753095737999360000 ≤ (1374973920713485538543542748157561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339805877684419691071084309774336 rfl
  have hInt80 : (1374973920713485538543542748157561 : Int) * 1099511627776 < ((3422673525434 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101895559066313062024653689585663 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.lo))) = N3.frac (3422673525434) 1099511627776 := root129_rdn_cert (3422673525434 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3422673525558 : Int)-1) * 441701436750732753095737999360000 < (1374973920762771191331804341337011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200677480568548442335479160897535 rfl
  have hInt84 : (1374973920762771191331804341337011 : Int) * 1099511627776 ≤ (3422673525558 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241023956182184310760258838462464 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.hi))) = N3.frac (3422673525558) 1099511627776 := root129_rup_cert (3422673525558 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082F02.g.lo = N3.frac (1711336762717) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3422673525434 : Int) * 549755813888 = (1711336762717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.lo))) = q11EdgeS002G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082F02.g.hi = N3.frac (1711336762779) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3422673525558 : Int) * 549755813888 = (1711336762779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F02AtanValue.hi))) = q11EdgeS002G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082F02.l.lo = N3.frac (3493737640901) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3493737640901 : Int) * 2199023255552 = (3493737640901 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.lo) = q11EdgeS002G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082F02.l.hi = N3.frac (3493737640951) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3493737640951 : Int) * 2199023255552 = (3493737640951 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F02LogValue.hi) = q11EdgeS002G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082F02.a.lo = N3.frac (105842943451) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105842943451 : Int) * 68719476736 = (105842943451 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G005082F02AtanValue.lo = q11EdgeS002G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082F02.a.hi = N3.frac (846743547609) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846743547609 : Int) * 549755813888 = (846743547609 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082F02AtanValue.hi = q11EdgeS002G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082F02_exact : edge (q11EdgeS002G005082X + frequencyEdge 2) q11EdgeS002G005082Y = q11EdgeS002G005082F02 := by
  rw [q11EdgeS002G005082F02U_exact]
  exact q11EdgeS002G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
