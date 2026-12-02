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
def q11EdgeS002G005082F00U : Rat := ((581581722874150253589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082F00LogArgument : Rat := ((339141968719933483402293266365713007380921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082F00AtanArgument : Rat := ((193860574291383417863 : Rat) / 10025901670000000000)
theorem q11EdgeS002G005082F00U_exact : q11EdgeS002G005082X + frequencyEdge 0 = q11EdgeS002G005082F00U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 2 + (1 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (581581722874150253589 : Int) * 200862558245140805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G005082X + frequencyEdge 0) = N3.frac (581581722874150253589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082F00U = N3.frac (581581722874150253589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581581722874150253589 : Int) * 200862558245140805000 = (581581722874150253589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X + frequencyEdge 0) = q11EdgeS002G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082F00LogArgument_exact : q11EdgeS002G005082F00U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082F00LogArgument := by
  have hBridge1 : q11EdgeS002G005082F00U = N3.frac (581581722874150253589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581581722874150253589 : Int) * (581581722874150253589 : Int) * (40345767304782582385052394276048025000000 : Int) = (338237300381264904302193266365713007380921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082F00U * q11EdgeS002G005082F00U) = N3.frac (338237300381264904302193266365713007380921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00U ^ 2) = (q11EdgeS002G005082F00U * q11EdgeS002G005082F00U) := pow_two q11EdgeS002G005082F00U
  have hBridge8 : (q11EdgeS002G005082F00U ^ 2) = N3.frac (338237300381264904302193266365713007380921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((338237300381264904302193266365713007380921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082F00U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082F00LogArgument = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 = (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082F00U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082F00AtanArgument_exact : q11EdgeS002G005082F00U / q11EdgeS002G005082Y = q11EdgeS002G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G005082F00U = N3.frac (581581722874150253589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581581722874150253589 : Int) * 40172511649028161 * (10025901670000000000 : Int) = (193860574291383417863 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082F00U / q11EdgeS002G005082Y) = N3.frac (193860574291383417863) (10025901670000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082F00AtanArgument = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hInt10 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193860574291383417863 : Int) * 10025901670000000000 = (193860574291383417863 : Int) * 10025901670000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082F00U / q11EdgeS002G005082Y) = q11EdgeS002G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082F00LogK : Int := 3
def q11EdgeS002G005082F00LogDown : Rat := ((288824084737 : Rat) / 274877906944)
def q11EdgeS002G005082F00LogUp : Rat := ((1155296338949 : Rat) / 1099511627776)
def q11EdgeS002G005082F00LogY : Rat := ((13946177793 : Rat) / 563701991681)
theorem q11EdgeS002G005082F00LogK_exact : logRed q11EdgeS002G005082F00LogArgument = q11EdgeS002G005082F00LogK := by
  have hBridge1 : q11EdgeS002G005082F00LogArgument = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11895824178081946819189272853410358262519 : Int) * 339141968719933483402293266365713007380921 + (99994956120779042223386427317195602938094 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082F00LogArgument.num = (339141968719933483402293266365713007380921 : Int) ∧ q11EdgeS002G005082F00LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-11895824178081946819189272853410358262519) (99994956120779042223386427317195602938094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 339141968719933483402293266365713007380921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (339141968719933483402293266365713007380921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 339141968719933483402293266365713007380921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339141968719933483402293266365713007380921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082F00LogArgument / pow2z (3 : Int)) = N3.frac (339141968719933483402293266365713007380921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322766138438260659080419154208384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322766138438260659080419154208384199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (339141968719933483402293266365713007380921 : Int) * 3 ≤ (4 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273638647593242186114796817736397777857237 rfl
  have hBridge42 : (q11EdgeS002G005082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322766138438260659080419154208384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322766138438260659080419154208384199999999 rfl
  have hInt45 : (2 : Int) * 322766138438260659080419154208384200000000 ≤ (339141968719933483402293266365713007380921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371893629283279132046041490680370622142763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 339141968719933483402293266365713007380921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G005082F00LogDown_exact : rdn (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK) = q11EdgeS002G005082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogArgument = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339141968719933483402293266365713007380921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK) = N3.frac (339141968719933483402293266365713007380921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322766138438260659080419154208384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155296338948 : Int) * 322766138438260659080419154208384200000000 ≤ (339141968719933483402293266365713007380921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305461629555546782848147113644929596061696 rfl
  have hInt18 : (339141968719933483402293266365713007380921 : Int) * 1099511627776 < ((1155296338948 : Int)+1) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17304508882713876232272040563454603938303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK)) = N3.frac (1155296338948) 1099511627776 := root129_rdn_cert (1155296338948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F00LogDown = N3.frac (288824084737) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155296338948 : Int) * 274877906944 = (288824084737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK)) = q11EdgeS002G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F00LogUp_exact : rup (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK) = q11EdgeS002G005082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogArgument = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339141968719933483402293266365713007380921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (339141968719933483402293266365713007380921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK) = N3.frac (339141968719933483402293266365713007380921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322766138438260659080419154208384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155296338949 : Int)-1) * 322766138438260659080419154208384200000000 < (339141968719933483402293266365713007380921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305461629555546782848147113644929596061695 rfl
  have hInt18 : (339141968719933483402293266365713007380921 : Int) * 1099511627776 ≤ (1155296338949 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17304508882713876232272040563454603938304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK)) = N3.frac (1155296338949) 1099511627776 := root129_rup_cert (1155296338949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F00LogUp = N3.frac (1155296338949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155296338949 : Int) * 1099511627776 = (1155296338949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082F00LogArgument / pow2z q11EdgeS002G005082F00LogK)) = q11EdgeS002G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F00LogY_exact : logCoordinate q11EdgeS002G005082F00LogDown = q11EdgeS002G005082F00LogY := by
  have hBridge1 : q11EdgeS002G005082F00LogDown = N3.frac (288824084737) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((288824084737 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (13946177793 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082F00LogDown - (1 : Rat)) = N3.frac (13946177793) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((288824084737 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563701991681 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082F00LogDown + (1 : Rat)) = N3.frac (563701991681) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13946177793 : Int) * 274877906944 * (563701991681 : Int) = (13946177793 : Int) * 274877906944 * (563701991681 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082F00LogDown - (1 : Rat)) / (q11EdgeS002G005082F00LogDown + (1 : Rat))) = N3.frac (13946177793) (563701991681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082F00LogDown = ((q11EdgeS002G005082F00LogDown - (1 : Rat)) / (q11EdgeS002G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082F00LogDown = N3.frac (13946177793) (563701991681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt23 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13946177793 : Int) * 563701991681 = (13946177793 : Int) * 563701991681 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082F00LogDown = q11EdgeS002G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082F00LogH0 : Rat := ((1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852 : Rat) / 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385)
def q11EdgeS002G005082F00LogH1 : Rat := ((3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249 : Rat) / 11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355)
def q11EdgeS002G005082F00LogH2 : Rat := ((2471599306244415508858060982500342867395449085333377682062802958780015712 : Rat) / 12352593366933175608672441793129349791470965991189084833628026537638541185)
def q11EdgeS002G005082F00LogH3 : Rat := ((1111214165947393663159060279579717837727060755255 : Rat) / 7774795995226288352974834347293286328332436362317)
def q11EdgeS002G005082F00LogH4 : Rat := ((3497109752551693822421012 : Rat) / 31458233607087493127370339)
def q11EdgeS002G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F00LogP1 : Rat := ((194495875033966350849 : Rat) / 317759935425126193205761)
def q11EdgeS002G005082F00LogP2 : Rat := ((37828645405228255259020208739997363020801 : Rat) / 100971376561380368220452394120692030238083589121)
def q11EdgeS002G005082F00LogP3 : Rat := ((7357515489439500123302881838624444400467300347574345251010049 : Rat) / 32084658095930326256292056605530778679145366210880739827605263734126081)
def q11EdgeS002G005082F00LogP4 : Rat := ((1431006413194496788535655908772154555281246068043242190304863970955139295958681601 : Rat) / 10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641)
def q11EdgeS002G005082F00LogP5 : Rat := ((278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249 : Rat) / 3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801)
def q11EdgeS002G005082F00LogP6 : Rat := ((54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401 : Rat) / 1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561)
theorem q11EdgeS002G005082F00LogH6_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 6 0 = q11EdgeS002G005082F00LogH6 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082F00LogH5_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 5 1 = q11EdgeS002G005082F00LogH5 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317759935425126193205761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH6)) = q11EdgeS002G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 5 0 q11EdgeS002G005082F00LogH6 q11EdgeS002G005082F00LogH5 q11EdgeS002G005082F00LogH6_exact hBridge32
theorem q11EdgeS002G005082F00LogH4_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 4 2 = q11EdgeS002G005082F00LogH4 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH4 = N3.frac (3497109752551693822421012) (31458233607087493127370339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3495359289676388125263371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (1 : Int) * (3495359289676388125263371 : Int) = (194495875033966350849 : Int) * 317759935425126193205761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH5) = N3.frac (194495875033966350849) (3495359289676388125263371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3495359289676388125263371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31458233607087493127370339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3495359289676388125263371 + (194495875033966350849 : Int) * 9) * (31458233607087493127370339 : Int) = (3497109752551693822421012 : Int) * 9 * 3495359289676388125263371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH5)) = N3.frac (3497109752551693822421012) (31458233607087493127370339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31458233607087493127370339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31458233607087493127370339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3497109752551693822421012 : Int) * 31458233607087493127370339 = (3497109752551693822421012 : Int) * 31458233607087493127370339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH5)) = q11EdgeS002G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 4 1 q11EdgeS002G005082F00LogH5 q11EdgeS002G005082F00LogH4 q11EdgeS002G005082F00LogH5_exact hBridge32
theorem q11EdgeS002G005082F00LogH3_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 3 3 = q11EdgeS002G005082F00LogH3 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH3 = N3.frac (1111214165947393663159060279579717837727060755255) (7774795995226288352974834347293286328332436362317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH4 = N3.frac (3497109752551693822421012) (31458233607087493127370339) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31458233607087493127370339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1110685142175184050424976335327612332618919480331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (3497109752551693822421012 : Int) * (1110685142175184050424976335327612332618919480331 : Int) = (75574824601373247726277750300786444020182132 : Int) * 317759935425126193205761 * 31458233607087493127370339 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH4) = N3.frac (75574824601373247726277750300786444020182132) (1110685142175184050424976335327612332618919480331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1110685142175184050424976335327612332618919480331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7774795995226288352974834347293286328332436362317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1110685142175184050424976335327612332618919480331 + (75574824601373247726277750300786444020182132 : Int) * 7) * (7774795995226288352974834347293286328332436362317 : Int) = (1111214165947393663159060279579717837727060755255 : Int) * 7 * 1110685142175184050424976335327612332618919480331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH4)) = N3.frac (1111214165947393663159060279579717837727060755255) (7774795995226288352974834347293286328332436362317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7774795995226288352974834347293286328332436362317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7774795995226288352974834347293286328332436362317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1111214165947393663159060279579717837727060755255 : Int) * 7774795995226288352974834347293286328332436362317 = (1111214165947393663159060279579717837727060755255 : Int) * 7774795995226288352974834347293286328332436362317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH4)) = q11EdgeS002G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 3 2 q11EdgeS002G005082F00LogH4 q11EdgeS002G005082F00LogH3 q11EdgeS002G005082F00LogH4_exact hBridge32
theorem q11EdgeS002G005082F00LogH2_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 2 4 = q11EdgeS002G005082F00LogH2 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH2 = N3.frac (2471599306244415508858060982500342867395449085333377682062802958780015712) (12352593366933175608672441793129349791470965991189084833628026537638541185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH3 = N3.frac (1111214165947393663159060279579717837727060755255) (7774795995226288352974834347293286328332436362317) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7774795995226288352974834347293286328332436362317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2470518673386635121734488358625869958294193198237816966725605307527708237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (1111214165947393663159060279579717837727060755255 : Int) * (2470518673386635121734488358625869958294193198237816966725605307527708237 : Int) = (216126571556077424714524774894581820251177419112143067439530250461495 : Int) * 317759935425126193205761 * 7774795995226288352974834347293286328332436362317 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH3) = N3.frac (216126571556077424714524774894581820251177419112143067439530250461495) (2470518673386635121734488358625869958294193198237816966725605307527708237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2470518673386635121734488358625869958294193198237816966725605307527708237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12352593366933175608672441793129349791470965991189084833628026537638541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2470518673386635121734488358625869958294193198237816966725605307527708237 + (216126571556077424714524774894581820251177419112143067439530250461495 : Int) * 5) * (12352593366933175608672441793129349791470965991189084833628026537638541185 : Int) = (2471599306244415508858060982500342867395449085333377682062802958780015712 : Int) * 5 * 2470518673386635121734488358625869958294193198237816966725605307527708237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH3)) = N3.frac (2471599306244415508858060982500342867395449085333377682062802958780015712) (12352593366933175608672441793129349791470965991189084833628026537638541185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12352593366933175608672441793129349791470965991189084833628026537638541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12352593366933175608672441793129349791470965991189084833628026537638541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2471599306244415508858060982500342867395449085333377682062802958780015712 : Int) * 12352593366933175608672441793129349791470965991189084833628026537638541185 = (2471599306244415508858060982500342867395449085333377682062802958780015712 : Int) * 12352593366933175608672441793129349791470965991189084833628026537638541185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH3)) = q11EdgeS002G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 2 3 q11EdgeS002G005082F00LogH3 q11EdgeS002G005082F00LogH2 q11EdgeS002G005082F00LogH3_exact hBridge32
theorem q11EdgeS002G005082F00LogH1_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 1 5 = q11EdgeS002G005082F00LogH1 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH1 = N3.frac (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249) (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH2 = N3.frac (2471599306244415508858060982500342867395449085333377682062802958780015712) (12352593366933175608672441793129349791470965991189084833628026537638541185) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12352593366933175608672441793129349791470965991189084833628026537638541185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (2471599306244415508858060982500342867395449085333377682062802958780015712 : Int) * (3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785 : Int) = (480715869801351767452961635315573640467531135966613465436626312899679627769465298683524539488 : Int) * 317759935425126193205761 * 12352593366933175608672441793129349791470965991189084833628026537638541185 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH2) = N3.frac (480715869801351767452961635315573640467531135966613465436626312899679627769465298683524539488) (3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785 + (480715869801351767452961635315573640467531135966613465436626312899679627769465298683524539488 : Int) * 3) * (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 : Int) = (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249 : Int) * 3 * 3925159270609528025058375536164975746273302036956937953752672138565676484941803567463802577766785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH2)) = N3.frac (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249) (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249 : Int) * 11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 = (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249 : Int) * 11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH2)) = q11EdgeS002G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 1 4 q11EdgeS002G005082F00LogH2 q11EdgeS002G005082F00LogH1 q11EdgeS002G005082F00LogH2_exact hBridge32
theorem q11EdgeS002G005082F00LogH0_exact : hsum (q11EdgeS002G005082F00LogY ^ 2) 0 6 = q11EdgeS002G005082F00LogH0 := by
  have hBridge1 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt2 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge6 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge8 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F00LogH0 = N3.frac (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852) (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F00LogH1 = N3.frac (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249) (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355) := rfl
  have hInt19 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (194495875033966350849 : Int) * (3926601418218932080360734421070922467194704630364837794148982017504375523825111963359853151385249 : Int) * (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) = (254569259582034819316912194868147223381199574427390908758657692414272798805897992240511496671456490442981559299075467 : Int) * 317759935425126193205761 * 11775477811828584075175126608494927238819906110870813861258016415697029454825410702391407733300355 := rfl
  have hBridge23 : ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH1) = N3.frac (254569259582034819316912194868147223381199574427390908758657692414272798805897992240511496671456490442981559299075467) (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 + (254569259582034819316912194868147223381199574427390908758657692414272798805897992240511496671456490442981559299075467 : Int) * 1) * (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) = (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852 : Int) * 1 * 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH1)) = N3.frac (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852) (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852 : Int) * 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 = (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852 : Int) * 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F00LogY ^ 2) * q11EdgeS002G005082F00LogH1)) = q11EdgeS002G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 0 5 q11EdgeS002G005082F00LogH1 q11EdgeS002G005082F00LogH0 q11EdgeS002G005082F00LogH1_exact hBridge32
theorem q11EdgeS002G005082F00LogP0_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F00LogP0 := by
  have hBridge1 : q11EdgeS002G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082F00LogP1_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F00LogP1 := by
  have hBridge1 : q11EdgeS002G005082F00LogP1 = N3.frac (194495875033966350849) (317759935425126193205761) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (194495875033966350849 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 1 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP0 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194495875033966350849 : Int) * 317759935425126193205761 = (194495875033966350849 : Int) * 317759935425126193205761 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP0 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 0 q11EdgeS002G005082F00LogP0 q11EdgeS002G005082F00LogP1 q11EdgeS002G005082F00LogP0_exact hBridge19
theorem q11EdgeS002G005082F00LogP2_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F00LogP2 := by
  have hBridge1 : q11EdgeS002G005082F00LogP2 = N3.frac (37828645405228255259020208739997363020801) (100971376561380368220452394120692030238083589121) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP1 = N3.frac (194495875033966350849) (317759935425126193205761) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100971376561380368220452394120692030238083589121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194495875033966350849 : Int) * (194495875033966350849 : Int) * (100971376561380368220452394120692030238083589121 : Int) = (37828645405228255259020208739997363020801 : Int) * 317759935425126193205761 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP1 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (37828645405228255259020208739997363020801) (100971376561380368220452394120692030238083589121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100971376561380368220452394120692030238083589121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100971376561380368220452394120692030238083589121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37828645405228255259020208739997363020801 : Int) * 100971376561380368220452394120692030238083589121 = (37828645405228255259020208739997363020801 : Int) * 100971376561380368220452394120692030238083589121 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP1 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 1 q11EdgeS002G005082F00LogP1 q11EdgeS002G005082F00LogP2 q11EdgeS002G005082F00LogP1_exact hBridge19
theorem q11EdgeS002G005082F00LogP3_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F00LogP3 := by
  have hBridge1 : q11EdgeS002G005082F00LogP3 = N3.frac (7357515489439500123302881838624444400467300347574345251010049) (32084658095930326256292056605530778679145366210880739827605263734126081) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP2 = N3.frac (37828645405228255259020208739997363020801) (100971376561380368220452394120692030238083589121) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (100971376561380368220452394120692030238083589121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32084658095930326256292056605530778679145366210880739827605263734126081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37828645405228255259020208739997363020801 : Int) * (194495875033966350849 : Int) * (32084658095930326256292056605530778679145366210880739827605263734126081 : Int) = (7357515489439500123302881838624444400467300347574345251010049 : Int) * 100971376561380368220452394120692030238083589121 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP2 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (7357515489439500123302881838624444400467300347574345251010049) (32084658095930326256292056605530778679145366210880739827605263734126081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32084658095930326256292056605530778679145366210880739827605263734126081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32084658095930326256292056605530778679145366210880739827605263734126081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7357515489439500123302881838624444400467300347574345251010049 : Int) * 32084658095930326256292056605530778679145366210880739827605263734126081 = (7357515489439500123302881838624444400467300347574345251010049 : Int) * 32084658095930326256292056605530778679145366210880739827605263734126081 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP2 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 2 q11EdgeS002G005082F00LogP2 q11EdgeS002G005082F00LogP3 q11EdgeS002G005082F00LogP2_exact hBridge19
theorem q11EdgeS002G005082F00LogP4_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F00LogP4 := by
  have hBridge1 : q11EdgeS002G005082F00LogP4 = N3.frac (1431006413194496788535655908772154555281246068043242190304863970955139295958681601) (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP3 = N3.frac (7357515489439500123302881838624444400467300347574345251010049) (32084658095930326256292056605530778679145366210880739827605263734126081) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (32084658095930326256292056605530778679145366210880739827605263734126081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7357515489439500123302881838624444400467300347574345251010049 : Int) * (194495875033966350849 : Int) * (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 : Int) = (1431006413194496788535655908772154555281246068043242190304863970955139295958681601 : Int) * 32084658095930326256292056605530778679145366210880739827605263734126081 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP3 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (1431006413194496788535655908772154555281246068043242190304863970955139295958681601) (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1431006413194496788535655908772154555281246068043242190304863970955139295958681601 : Int) * 10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 = (1431006413194496788535655908772154555281246068043242190304863970955139295958681601 : Int) * 10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP3 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 3 q11EdgeS002G005082F00LogP3 q11EdgeS002G005082F00LogP4 q11EdgeS002G005082F00LogP3_exact hBridge19
theorem q11EdgeS002G005082F00LogP5_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F00LogP5 := by
  have hBridge1 : q11EdgeS002G005082F00LogP5 = N3.frac (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249) (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP4 = N3.frac (1431006413194496788535655908772154555281246068043242190304863970955139295958681601) (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1431006413194496788535655908772154555281246068043242190304863970955139295958681601 : Int) * (194495875033966350849 : Int) * (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 : Int) = (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249 : Int) * 10195218884700072792359416977051885055255329966121916762993953606664094766082606668737149552641 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP4 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249) (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249 : Int) * 3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 = (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249 : Int) * 3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP4 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 4 q11EdgeS002G005082F00LogP4 q11EdgeS002G005082F00LogP5 q11EdgeS002G005082F00LogP4_exact hBridge19
theorem q11EdgeS002G005082F00LogP6_exact : (q11EdgeS002G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F00LogP6 := by
  have hBridge1 : q11EdgeS002G005082F00LogP6 = N3.frac (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401) (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561) := rfl
  have hBridge2 : q11EdgeS002G005082F00LogP5 = N3.frac (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249) (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801) := rfl
  have hBridge3 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hInt4 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge8 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge10 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge9.trans hBridge8
  have hInt11 : (3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278324844513481263968665705470966225408356763520716297457319525926268639023049348799095302067047029249 : Int) * (194495875033966350849 : Int) * (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 : Int) = (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401 : Int) * 3239632094447322218347423161239313591767707312067918464994990499920312813594374225445218073693042976086946054813964801 * 317759935425126193205761 := rfl
  have hBridge15 : (q11EdgeS002G005082F00LogP5 * (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401) (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401 : Int) * 1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 = (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401 : Int) * 1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 := rfl
  have hBridge19 : (q11EdgeS002G005082F00LogP5 * (q11EdgeS002G005082F00LogY ^ 2)) = q11EdgeS002G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00LogY ^ 2) 5 q11EdgeS002G005082F00LogP5 q11EdgeS002G005082F00LogP6 q11EdgeS002G005082F00LogP5_exact hBridge19
def q11EdgeS002G005082F00LogPositive : QI := ⟨((1170392918531 : Rat) / 549755813888), ((292598229633 : Rat) / 137438953472)⟩
theorem q11EdgeS002G005082F00LogPositive_exact : logPos q11EdgeS002G005082F00LogArgument q11EdgeS002G005082F00LogK = q11EdgeS002G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082F00LogArgument q11EdgeS002G005082F00LogK q11EdgeS002G005082F00LogDown q11EdgeS002G005082F00LogUp q11EdgeS002G005082F00LogY q11EdgeS002G005082F00LogH0 q11EdgeS002G005082F00LogP6 q11EdgeS002G005082F00LogPositive
    q11EdgeS002G005082F00LogDown_exact q11EdgeS002G005082F00LogUp_exact q11EdgeS002G005082F00LogY_exact q11EdgeS002G005082F00LogH0_exact q11EdgeS002G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00LogDown = N3.frac (288824084737) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082F00LogUp = N3.frac (1155296338949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F00LogY = N3.frac (13946177793) (563701991681) := rfl
  have hBridge7 : q11EdgeS002G005082F00LogH0 = N3.frac (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852) (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385) := rfl
  have hBridge8 : q11EdgeS002G005082F00LogP6 = N3.frac (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401) (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (288824084737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288824084736 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563701991681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563701991680 rfl
  have hInt15 : (0 : Int) * 563701991681 ≤ (13946177793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13946177793 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G005082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13946177793 : Int) * (1247512925621801088883074829272003880053948514720575999931830000161734706032639974788649469868493002283917212662675523852 : Int) * (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) = (17398037059787223062444357357550486868618212417961430610418057062106770965629786749561543105141199738827864512286663790709404218636 : Int) * 563701991681 * 1247258356362219054063757917077135732830567315146148609023071342469320433233834076796408958371821545793474231103376448385 := rfl
  have hBridge21 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0) = N3.frac (17398037059787223062444357357550486868618212417961430610418057062106770965629786749561543105141199738827864512286663790709404218636) (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17398037059787223062444357357550486868618212417961430610418057062106770965629786749561543105141199738827864512286663790709404218636 : Int) * (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) = (34796074119574446124888714715100973737236424835922861220836114124213541931259573499123086210282399477655729024573327581418808437272 : Int) * 1 * 703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) = N3.frac (34796074119574446124888714715100973737236424835922861220836114124213541931259573499123086210282399477655729024573327581418808437272) (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (580289083516111044048225290886650010604824465410022539231633774952119035317007729380124825815262562622079899310061580690714391709850375725644128863991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13946177793 : Int) * (54133034177342167050429886290415544600666518628379261027028410588842366052557120561342866763070668463731802191854698982401 : Int) * (580289083516111044048225290886650010604824465410022539231633774952119035317007729380124825815262562622079899310061580690714391709850375725644128863991041 : Int) = (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 563701991681 * 1029425285132747428725729464248829033231801896862850440895520315276427151405539100309746286676367870759344859796579521340104221269708804418561 := rfl
  have hBridge31 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) = N3.frac (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993) (580289083516111044048225290886650010604824465410022539231633774952119035317007729380124825815262562622079899310061580690714391709850375725644128863991041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563701991681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13946177793 : Int) * (13946177793 : Int) * (317759935425126193205761 : Int) = (194495875033966350849 : Int) * 563701991681 * 563701991681 := rfl
  have hBridge36 : (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) = N3.frac (194495875033966350849) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G005082F00LogY ^ 2) = (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogY) := pow_two q11EdgeS002G005082F00LogY
  have hBridge38 : (q11EdgeS002G005082F00LogY ^ 2) = N3.frac (194495875033966350849) (317759935425126193205761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 317759935425126193205761 - (194495875033966350849 : Int) * 1) * (317759935425126193205761 : Int) = (317565439550092226854912 : Int) * 1 * 317759935425126193205761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2)) = N3.frac (317565439550092226854912) (317759935425126193205761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (580289083516111044048225290886650010604824465410022539231633774952119035317007729380124825815262562622079899310061580690714391709850375725644128863991041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (317759935425126193205761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (579933897665131669987091793995676910270738055221302231205347439674817093300938388384552458142654063226614286966968031024829580677789543826416300481052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317565439550092226854912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 317759935425126193205761 * (579933897665131669987091793995676910270738055221302231205347439674817093300938388384552458142654063226614286966968031024829580677789543826416300481052672 : Int) = (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 580289083516111044048225290886650010604824465410022539231633774952119035317007729380124825815262562622079899310061580690714391709850375725644128863991041 * (317565439550092226854912 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))) = N3.frac (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993) (579933897665131669987091793995676910270738055221302231205347439674817093300938388384552458142654063226614286966968031024829580677789543826416300481052672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (579933897665131669987091793995676910270738055221302231205347439674817093300938388384552458142654063226614286966968031024829580677789543826416300481052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * (289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 : Int) = (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 1 * 579933897665131669987091793995676910270738055221302231205347439674817093300938388384552458142654063226614286966968031024829580677789543826416300481052672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2)))) = N3.frac (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993) (289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G005082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G005082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G005082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1155296338949 : Int) * 274877906944 - (288824084737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155296338948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (288824084737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1155296338948 : Int) = (1 : Int) * 1099511627776 * (288824084737 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) / q11EdgeS002G005082F00LogDown) = N3.frac (1) (1155296338948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((34796074119574446124888714715100973737236424835922861220836114124213541931259573499123086210282399477655729024573327581418808437272 : Int) * 289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 - (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185) * (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) = (5525015286200123687248050703100740958567071003459877299338877890537553739634728842710510366719090835920688607678361081680872286822717521164267801350457727 : Int) * 703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 * 289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) = N3.frac (5525015286200123687248050703100740958567071003459877299338877890537553739634728842710510366719090835920688607678361081680872286822717521164267801350457727) (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G005082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5525015286200123687248050703100740958567071003459877299338877890537553739634728842710510366719090835920688607678361081680872286822717521164267801350457727 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) * (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Int) = (22665806116684609600661277058186857129310413813573502279875301626573793357516680000134823072989579033540970575023275421057394940679719681109093657082063502167912161164111 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogK : Rat) * L2.lo)) = N3.frac (22665806116684609600661277058186857129310413813573502279875301626573793357516680000134823072989579033540970575023275421057394940679719681109093657082063502167912161164111) (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((34796074119574446124888714715100973737236424835922861220836114124213541931259573499123086210282399477655729024573327581418808437272 : Int) * 289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 + (754948919111759353881201591286908416851816455093723669716893992534199459019749185636623582710093949018561885635912728431060524020993 : Int) * 703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185) * (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) = (5525015286200123687829361370816795661055596228750796780314776560959720965316737216961843950164297708860888766365133422425164938762370322056184404846622337 : Int) * 703082019622153338636548154615813454703364295265024768502713083429710368852502052686023637782786424311689571565523382158532595885185 * 289966948832565834993545896997838455135369027610651115602673719837408546650469194192276229071327031613307143483484015512414790338894771913208150240526336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) = N3.frac (5525015286200123687829361370816795661055596228750796780314776560959720965316737216961843950164297708860888766365133422425164938762370322056184404846622337) (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155296338948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5525015286200123687829361370816795661055596228750796780314776560959720965316737216961843950164297708860888766365133422425164938762370322056184404846622337 : Int) * 1155296338948 + (1 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) * (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) = (5525015286296754544811210294546113662796526476187204045253572370026892919895998834528998937814196604238809330978620975077266521082184958429843724715734657 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 * 1155296338948 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) / q11EdgeS002G005082F00LogDown)) = N3.frac (5525015286296754544811210294546113662796526476187204045253572370026892919895998834528998937814196604238809330978620975077266521082184958429843724715734657) (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G005082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5525015286296754544811210294546113662796526476187204045253572370026892919895998834528998937814196604238809330978620975077266521082184958429843724715734657 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360) * (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Int) = (22665806116693825037396246332454720044697281430585510008604172562622266831903120099682275564986000626979138124907846745874076228920428172928705683888580186848827556283569 : Int) * 111637275300537846472515170344167805227117075630100679507029382137402290460430639764026348192460907171123250241141345972279694280474487186585137842602639360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) / q11EdgeS002G005082F00LogDown)) + ((q11EdgeS002G005082F00LogK : Rat) * L2.hi)) = N3.frac (22665806116693825037396246332454720044697281430585510008604172562622266831903120099682275564986000626979138124907846745874076228920428172928705683888580186848827556283569) (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340785837062 : Int) * 10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 ≤ (22665806116684609600661277058186857129310413813573502279875301626573793357516680000134823072989579033540970575023275421057394940679719681109093657082063502167912161164111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773007928724978762354811460202006040311274354260557252643143217095281407532488646771128452981927819162569819997998946826372216506380067943113660008405196937736681947136 rfl
  have hInt114 : (22665806116684609600661277058186857129310413813573502279875301626573793357516680000134823072989579033540970575023275421057394940679719681109093657082063502167912161164111 : Int) * 1099511627776 < ((2340785837062 : Int)+1) * 10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4873552292044698063408430340503694378839752908436727398829843208056761978967930947423889189273941776472200596370613912163314203979544384512896952727594803062263318052863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogK : Rat) * L2.lo))) = N3.frac (2340785837062) 1099511627776 := root129_rdn_cert (2340785837062 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340785837064 : Int)-1) * 10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 < (22665806116693825037396246332454720044697281430585510008604172562622266831903120099682275564986000626979138124907846745874076228920428172928705683888580186848827556283569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5258927553088115388194914401336075975855014244136794862444023854536234736371039481589228979081341403734497660791454119578726944108055370306810025288614446471208232812543 rfl
  have hInt118 : (22665806116693825037396246332454720044697281430585510008604172562622266831903120099682275564986000626979138124907846745874076228920428172928705683888580186848827556283569 : Int) * 1099511627776 ≤ (2340785837064 : Int) * 10646560220769676825763241800705700419151027262697284651472986425152043386500419594195017642255869595634770416368612858989686420485924452456010612736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5387632667681561437568327399369624443296013018560489789028962570615808650129380112605788663174528191900272755577158739410959476377869082149200587447385553528791767187456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) / q11EdgeS002G005082F00LogDown)) + ((q11EdgeS002G005082F00LogK : Rat) * L2.hi))) = N3.frac (2340785837064) 1099511627776 := root129_rup_cert (2340785837064 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G005082F00LogPositive.lo = N3.frac (1170392918531) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G005082F00LogPositive.hi = N3.frac (292598229633) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340785837062 : Int) * 549755813888 = (1170392918531 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogK : Rat) * L2.lo))) = q11EdgeS002G005082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340785837064 : Int) * 137438953472 = (292598229633 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082F00LogY * q11EdgeS002G005082F00LogP6) / ((1 : Rat) - (q11EdgeS002G005082F00LogY ^ 2))))) + ((q11EdgeS002G005082F00LogUp - q11EdgeS002G005082F00LogDown) / q11EdgeS002G005082F00LogDown)) + ((q11EdgeS002G005082F00LogK : Rat) * L2.hi))) = q11EdgeS002G005082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G005082F00LogValue : QI := ⟨((1170392918531 : Rat) / 549755813888), ((292598229633 : Rat) / 137438953472)⟩
theorem q11EdgeS002G005082F00LogValue_exact : logI q11EdgeS002G005082F00LogArgument = q11EdgeS002G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082F00LogArgument q11EdgeS002G005082F00LogK q11EdgeS002G005082F00LogPositive q11EdgeS002G005082F00LogValue q11EdgeS002G005082F00LogK_exact q11EdgeS002G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00LogArgument = N3.frac (339141968719933483402293266365713007380921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (339141968719933483402293266365713007380921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339141968719933483402293266365713007380920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F00LogPositive.lo = N3.frac (1170392918531) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G005082F00LogPositive.hi = N3.frac (292598229633) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G005082F00LogValue.lo = N3.frac (1170392918531) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G005082F00LogValue.hi = N3.frac (292598229633) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170392918531 : Int) * 549755813888 = (1170392918531 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G005082F00LogPositive.lo = q11EdgeS002G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292598229633 : Int) * 137438953472 = (292598229633 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G005082F00LogPositive.hi = q11EdgeS002G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082F00AtanMagnitude : Rat := ((193860574291383417863 : Rat) / 10025901670000000000)
def q11EdgeS002G005082F00AtanReduced : Rat := ((10025901670000000000 : Rat) / 193860574291383417863)
def q11EdgeS002G005082F00AtanRatio : Rat := ((10025901670000000000 : Rat) / 193860574291383417863)
def q11EdgeS002G005082F00AtanDown : Rat := ((28431762119 : Rat) / 549755813888)
def q11EdgeS002G005082F00AtanUp : Rat := ((56863524239 : Rat) / 1099511627776)
def q11EdgeS002G005082F00AtanIndex : Nat := 0
theorem q11EdgeS002G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082F00AtanArgument = q11EdgeS002G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082F00AtanArgument = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (0 : Int) * 10025901670000000000 ≤ (193860574291383417863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193860574291383417863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082F00AtanMagnitude = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193860574291383417863 : Int) * 10025901670000000000 = (193860574291383417863 : Int) * 10025901670000000000 := rfl
  have hBridge11 : q11EdgeS002G005082F00AtanArgument = q11EdgeS002G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082F00AtanMagnitude = q11EdgeS002G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G005082F00AtanMagnitude = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (1 : Int) * 10025901670000000000 < (193860574291383417863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183834672621383417862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10025901670000000000 * (193860574291383417863 : Int) = (10025901670000000000 : Int) * 1 * (193860574291383417863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082F00AtanMagnitude) = N3.frac (10025901670000000000) (193860574291383417863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082F00AtanReduced = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hInt14 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10025901670000000000 : Int) * 193860574291383417863 = (10025901670000000000 : Int) * 193860574291383417863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082F00AtanMagnitude) = q11EdgeS002G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082F00AtanIndex_exact : atIdx q11EdgeS002G005082F00AtanReduced = q11EdgeS002G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G005082F00AtanReduced = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (193860574291383417863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193860574291383417862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10025901670000000000 : Int) * 8 < (1 : Int) * 193860574291383417863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113653360931383417862 rfl
  have hBridge13 : q11EdgeS002G005082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082F00AtanIndex]
theorem q11EdgeS002G005082F00AtanRatio_exact : (q11EdgeS002G005082F00AtanReduced - (q11EdgeS002G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082F00AtanReduced * ((q11EdgeS002G005082F00AtanIndex : Rat) / 4)) = q11EdgeS002G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G005082F00AtanReduced = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10025901670000000000 : Int) * 1 - (0 : Int) * 193860574291383417863) * (193860574291383417863 : Int) = (10025901670000000000 : Int) * 193860574291383417863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082F00AtanReduced - ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10025901670000000000) (193860574291383417863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10025901670000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 193860574291383417863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082F00AtanReduced * ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082F00AtanReduced * ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10025901670000000000 : Int) * 1 * (193860574291383417863 : Int) = (10025901670000000000 : Int) * 193860574291383417863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F00AtanReduced - ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F00AtanReduced * ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10025901670000000000) (193860574291383417863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082F00AtanRatio = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hInt35 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (193860574291383417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10025901670000000000 : Int) * 193860574291383417863 = (10025901670000000000 : Int) * 193860574291383417863 := rfl
  have hBridge38 : ((q11EdgeS002G005082F00AtanReduced - ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F00AtanReduced * ((q11EdgeS002G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082F00AtanDown_exact : rdn q11EdgeS002G005082F00AtanRatio = q11EdgeS002G005082F00AtanDown := by
  have hBridge1 : q11EdgeS002G005082F00AtanRatio = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hInt2 : 0 < (193860574291383417863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56863524238 : Int) * 193860574291383417863 ≤ (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93136129716017336606 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 < ((56863524238 : Int)+1) * 193860574291383417863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100724444575366081256 rfl
  have hBridge5 : (rdn q11EdgeS002G005082F00AtanRatio) = N3.frac (56863524238) 1099511627776 := root129_rdn_cert (56863524238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56863524238 : Int) * 549755813888 = (28431762119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082F00AtanRatio) = q11EdgeS002G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082F00AtanUp_exact : rup q11EdgeS002G005082F00AtanRatio = q11EdgeS002G005082F00AtanUp := by
  have hBridge1 : q11EdgeS002G005082F00AtanRatio = N3.frac (10025901670000000000) (193860574291383417863) := rfl
  have hInt2 : 0 < (193860574291383417863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56863524239 : Int)-1) * 193860574291383417863 < (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93136129716017336605 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 ≤ (56863524239 : Int) * 193860574291383417863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100724444575366081257 rfl
  have hBridge5 : (rup q11EdgeS002G005082F00AtanRatio) = N3.frac (56863524239) 1099511627776 := root129_rup_cert (56863524239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F00AtanUp = N3.frac (56863524239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56863524239 : Int) * 1099511627776 = (56863524239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082F00AtanRatio) = q11EdgeS002G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082F00AtanH0 : Rat := ((8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G005082F00AtanH1 : Rat := ((9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G005082F00AtanH2 : Rat := ((19095166347128042022057997056386466066640028948483385926834884633060189717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G005082F00AtanH3 : Rat := ((9024270419920027262894457803232810710655237386719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G005082F00AtanH4 : Rat := ((3317270718065507600110535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F00AtanP1 : Rat := ((808365097191403370161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082F00AtanP2 : Rat := ((653454130357267016809282591342988785165921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082F00AtanP3 : Rat := ((528229511596376119493942678446049814562237266818521482965483281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082F00AtanP4 : Rat := ((427002300480972115421249984600160746095360009653670307727151130312216309419499778241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082F00AtanP5 : Rat := ((345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082F00AtanP6 : Rat := ((279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082F00AtanH6_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 6 0 = q11EdgeS002G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082F00AtanH5_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 5 1 = q11EdgeS002G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-808365097191403370161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH6)) = q11EdgeS002G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 5 0 q11EdgeS002G005082F00AtanH6 q11EdgeS002G005082F00AtanH5 q11EdgeS002G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb4027fc4ee71936 : q11EdgeS002G005082F00AtanH4 = N3.frac (3317270718065507600110535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanH4_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 4 2 = q11EdgeS002G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH4 = N3.frac (3317270718065507600110535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb4027fc4ee71936
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-808365097191403370161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-808365097191403370161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH5) = N3.frac (-808365097191403370161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-808365097191403370161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317270718065507600110535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH5)) = N3.frac (3317270718065507600110535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317270718065507600110535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317270718065507600110535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH5)) = q11EdgeS002G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 4 1 q11EdgeS002G005082F00AtanH5 q11EdgeS002G005082F00AtanH4 q11EdgeS002G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1718080371d5ab7 : q11EdgeS002G005082F00AtanH3 = N3.frac (9024270419920027262894457803232810710655237386719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanH3_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 3 3 = q11EdgeS002G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH3 = N3.frac (9024270419920027262894457803232810710655237386719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1718080371d5ab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH4 = N3.frac (3317270718065507600110535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb4027fc4ee71936
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-808365097191403370161 : Int) * (3317270718065507600110535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2681565866419220498691728457027210495120746135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH4) = N3.frac (-2681565866419220498691728457027210495120746135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2681565866419220498691728457027210495120746135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024270419920027262894457803232810710655237386719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH4)) = N3.frac (9024270419920027262894457803232810710655237386719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024270419920027262894457803232810710655237386719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024270419920027262894457803232810710655237386719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH4)) = q11EdgeS002G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 3 2 q11EdgeS002G005082F00AtanH4 q11EdgeS002G005082F00AtanH3 q11EdgeS002G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7cc221fae5d00677 : q11EdgeS002G005082F00AtanH2 = N3.frac (19095166347128042022057997056386466066640028948483385926834884633060189717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanH2_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 2 4 = q11EdgeS002G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH2 = N3.frac (19095166347128042022057997056386466066640028948483385926834884633060189717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7cc221fae5d00677
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH3 = N3.frac (9024270419920027262894457803232810710655237386719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1718080371d5ab7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-808365097191403370161 : Int) * (9024270419920027262894457803232810710655237386719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7294905235080159342229238769089697510889024474585120815126503062291759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH3) = N3.frac (-7294905235080159342229238769089697510889024474585120815126503062291759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7294905235080159342229238769089697510889024474585120815126503062291759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19095166347128042022057997056386466066640028948483385926834884633060189717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH3)) = N3.frac (19095166347128042022057997056386466066640028948483385926834884633060189717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19095166347128042022057997056386466066640028948483385926834884633060189717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19095166347128042022057997056386466066640028948483385926834884633060189717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH3)) = q11EdgeS002G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 2 3 q11EdgeS002G005082F00AtanH3 q11EdgeS002G005082F00AtanH2 q11EdgeS002G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41ad70db988e8df8 : q11EdgeS002G005082F00AtanH1 = N3.frac (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanH1_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 1 5 = q11EdgeS002G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH1 = N3.frac (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41ad70db988e8df8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH2 = N3.frac (19095166347128042022057997056386466066640028948483385926834884633060189717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7cc221fae5d00677
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-808365097191403370161 : Int) * (19095166347128042022057997056386466066640028948483385926834884633060189717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15435866000082174553206207776522689849040462618647347422000637535500105153970457699595836834437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH2) = N3.frac (-15435866000082174553206207776522689849040462618647347422000637535500105153970457699595836834437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15435866000082174553206207776522689849040462618647347422000637535500105153970457699595836834437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH2)) = N3.frac (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH2)) = q11EdgeS002G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 1 4 q11EdgeS002G005082F00AtanH2 q11EdgeS002G005082F00AtanH1 q11EdgeS002G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a22ea3981ea0917 : q11EdgeS002G005082F00AtanH0 = N3.frac (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanH0_exact : hsum (-q11EdgeS002G005082F00AtanDown ^ 2) 0 6 = q11EdgeS002G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge8 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (-808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F00AtanH0 = N3.frac (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a22ea3981ea0917
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F00AtanH1 = N3.frac (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41ad70db988e8df8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-808365097191403370161 : Int) * (9621536893721211361252458130605636264706130331607657141987503491506155298270403898849315141336443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7777714606223620300582984493150586764009353403091138775272081110869021369804451541887306303132435523288532231768077323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH1) = N3.frac (-7777714606223620300582984493150586764009353403091138775272081110869021369804451541887306303132435523288532231768077323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7777714606223620300582984493150586764009353403091138775272081110869021369804451541887306303132435523288532231768077323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH1)) = N3.frac (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F00AtanDown ^ 2)) * q11EdgeS002G005082F00AtanH1)) = q11EdgeS002G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F00AtanDown ^ 2) 0 5 q11EdgeS002G005082F00AtanH1 q11EdgeS002G005082F00AtanH0 q11EdgeS002G005082F00AtanH1_exact hBridge33
theorem q11EdgeS002G005082F00AtanP0_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7701f0fff4a1dfe : q11EdgeS002G005082F00AtanP1 = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP1_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP1 = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7701f0fff4a1dfe
  have hBridge2 : q11EdgeS002G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP0 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (808365097191403370161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (808365097191403370161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP0 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 0 q11EdgeS002G005082F00AtanP0 q11EdgeS002G005082F00AtanP1 q11EdgeS002G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2497cbab1cb6707b : q11EdgeS002G005082F00AtanP2 = N3.frac (653454130357267016809282591342988785165921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP2_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP2 = N3.frac (653454130357267016809282591342988785165921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2497cbab1cb6707b
  have hBridge2 : q11EdgeS002G005082F00AtanP1 = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a7701f0fff4a1dfe
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (808365097191403370161 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (653454130357267016809282591342988785165921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP1 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (653454130357267016809282591342988785165921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (653454130357267016809282591342988785165921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (653454130357267016809282591342988785165921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP1 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 1 q11EdgeS002G005082F00AtanP1 q11EdgeS002G005082F00AtanP2 q11EdgeS002G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30639eeae23c4bb9 : q11EdgeS002G005082F00AtanP3 = N3.frac (528229511596376119493942678446049814562237266818521482965483281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP3_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP3 = N3.frac (528229511596376119493942678446049814562237266818521482965483281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30639eeae23c4bb9
  have hBridge2 : q11EdgeS002G005082F00AtanP2 = N3.frac (653454130357267016809282591342988785165921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2497cbab1cb6707b
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (653454130357267016809282591342988785165921 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (528229511596376119493942678446049814562237266818521482965483281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP2 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (528229511596376119493942678446049814562237266818521482965483281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528229511596376119493942678446049814562237266818521482965483281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (528229511596376119493942678446049814562237266818521482965483281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP2 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 2 q11EdgeS002G005082F00AtanP2 q11EdgeS002G005082F00AtanP3 q11EdgeS002G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39a64bd61f644cad : q11EdgeS002G005082F00AtanP4 = N3.frac (427002300480972115421249984600160746095360009653670307727151130312216309419499778241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP4_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP4 = N3.frac (427002300480972115421249984600160746095360009653670307727151130312216309419499778241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39a64bd61f644cad
  have hBridge2 : q11EdgeS002G005082F00AtanP3 = N3.frac (528229511596376119493942678446049814562237266818521482965483281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30639eeae23c4bb9
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528229511596376119493942678446049814562237266818521482965483281 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (427002300480972115421249984600160746095360009653670307727151130312216309419499778241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP3 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (427002300480972115421249984600160746095360009653670307727151130312216309419499778241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (427002300480972115421249984600160746095360009653670307727151130312216309419499778241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (427002300480972115421249984600160746095360009653670307727151130312216309419499778241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP3 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 3 q11EdgeS002G005082F00AtanP3 q11EdgeS002G005082F00AtanP4 q11EdgeS002G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95b21a3419829a19 : q11EdgeS002G005082F00AtanP5 = N3.frac (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP5_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP5 = N3.frac (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_95b21a3419829a19
  have hBridge2 : q11EdgeS002G005082F00AtanP4 = N3.frac (427002300480972115421249984600160746095360009653670307727151130312216309419499778241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39a64bd61f644cad
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (427002300480972115421249984600160746095360009653670307727151130312216309419499778241 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP4 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP4 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 4 q11EdgeS002G005082F00AtanP4 q11EdgeS002G005082F00AtanP5 q11EdgeS002G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c1e88d3b155ea20 : q11EdgeS002G005082F00AtanP6 = N3.frac (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanP6_exact : (q11EdgeS002G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G005082F00AtanP6 = N3.frac (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c1e88d3b155ea20
  have hBridge2 : q11EdgeS002G005082F00AtanP5 = N3.frac (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_95b21a3419829a19
  have hBridge3 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28431762119 : Int) * (28431762119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (808365097191403370161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F00AtanDown ^ 2) = (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanDown) := pow_two q11EdgeS002G005082F00AtanDown
  have hBridge10 : (q11EdgeS002G005082F00AtanDown ^ 2) = N3.frac (808365097191403370161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345173756129253850115351993807650174980708182318602262044176364310649063634014637701386281463119536466801 : Int) * (808365097191403370161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F00AtanP5 * (q11EdgeS002G005082F00AtanDown ^ 2)) = N3.frac (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F00AtanP5 * (q11EdgeS002G005082F00AtanDown ^ 2)) = q11EdgeS002G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F00AtanDown ^ 2) 5 q11EdgeS002G005082F00AtanP5 q11EdgeS002G005082F00AtanP6 q11EdgeS002G005082F00AtanP5_exact hBridge19
def q11EdgeS002G005082F00AtanSeries : QI := ⟨((975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Rat) / (45045 * 2 ^ 507)), ((975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G005082F00AtanShifted : QI := ⟨((975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Rat) / (45045 * 2 ^ 507)), ((975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G005082F00AtanPositive : QI := ⟨((546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G005082F00AtanValue : QI := ⟨((104393494845 : Rat) / 68719476736), ((835147958761 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4b343944dd54356e : q11EdgeS002G005082F00AtanSeries.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8ae896f8f81dd67 : q11EdgeS002G005082F00AtanSeries.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanSeries_exact : atser q11EdgeS002G005082F00AtanRatio = q11EdgeS002G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082F00AtanRatio q11EdgeS002G005082F00AtanDown q11EdgeS002G005082F00AtanUp q11EdgeS002G005082F00AtanH0 q11EdgeS002G005082F00AtanP6 q11EdgeS002G005082F00AtanSeries
    q11EdgeS002G005082F00AtanDown_exact q11EdgeS002G005082F00AtanUp_exact q11EdgeS002G005082F00AtanH0_exact q11EdgeS002G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00AtanDown = N3.frac (28431762119) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082F00AtanUp = N3.frac (56863524239) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F00AtanH0 = N3.frac (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a22ea3981ea0917
  have hBridge7 : q11EdgeS002G005082F00AtanP6 = N3.frac (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c1e88d3b155ea20
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28431762119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28431762119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28431762119 : Int) * (8730011179506216089814416948114697210650473627215326314308941464214662238677416973645340378380146456981989290898671438837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (248209601151931343747413841525479036620927099423669242159392849585246827922008320572057209910889774617292586186236518082153042015603 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) = N3.frac (248209601151931343747413841525479036620927099423669242159392849585246827922008320572057209910889774617292586186236518082153042015603) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28431762119 : Int) * (279026416921346053300390292897827663259922189204099511716008949019258577649987767425810325979854670632313428952842849890524961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) = N3.frac (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat)) = N3.frac (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((248209601151931343747413841525479036620927099423669242159392849585246827922008320572057209910889774617292586186236518082153042015603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) - ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat))) = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((248209601151931343747413841525479036620927099423669242159392849585246827922008320572057209910889774617292586186236518082153042015603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7933212710824627320716191657527771293663743749900667256713619922590758229494742246710536169073073581609030726636435176877430883183752359 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (975217735403661145304345856625803249482255114370034063666363345986262748999705649748980867929202586834144913764470104006723393017319287613997849432782432351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) + ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat))) = N3.frac (975217735403661145304345856625803249482255114370034063666363345986262748999705649748980867929202586834144913764470104006723393017319287613997849432782432351) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56863524239 : Int) * 549755813888 - (28431762119 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082F00AtanUp - q11EdgeS002G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((975217735403661145304345856625803249482255114370034063666363345986262748999705649748980867929202586834144913764470104006723393017319287613997849432782432351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) + ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F00AtanUp - q11EdgeS002G005082F00AtanDown)) = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082F00AtanSeries.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b343944dd54356e
  have hBridge52 : q11EdgeS002G005082F00AtanSeries.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8ae896f8f81dd67
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) - ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat))) = q11EdgeS002G005082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanH0) + ((q11EdgeS002G005082F00AtanDown * q11EdgeS002G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F00AtanUp - q11EdgeS002G005082F00AtanDown)) = q11EdgeS002G005082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7443a6b7c9a3f668 : q11EdgeS002G005082F00AtanShifted.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6132a980fc8fa1ab : q11EdgeS002G005082F00AtanShifted.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanShifted_exact : atanS q11EdgeS002G005082F00AtanReduced = q11EdgeS002G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082F00AtanReduced q11EdgeS002G005082F00AtanRatio q11EdgeS002G005082F00AtanIndex q11EdgeS002G005082F00AtanSeries q11EdgeS002G005082F00AtanShifted
    q11EdgeS002G005082F00AtanIndex_exact q11EdgeS002G005082F00AtanRatio_exact q11EdgeS002G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00AtanSeries.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b343944dd54356e
  have hBridge5 : q11EdgeS002G005082F00AtanSeries.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8ae896f8f81dd67
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082F00AtanSeries.lo) = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082F00AtanSeries.hi) = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082F00AtanShifted.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7443a6b7c9a3f668
  have hBridge17 : q11EdgeS002G005082F00AtanShifted.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6132a980fc8fa1ab
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082F00AtanSeries.lo) = q11EdgeS002G005082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082F00AtanSeries.hi) = q11EdgeS002G005082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cdfb5d8c5738daa : q11EdgeS002G005082F00AtanPositive.lo = N3.frac (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c479f4ca2579d8a : q11EdgeS002G005082F00AtanPositive.hi = N3.frac (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F00AtanPositive_exact : atanP q11EdgeS002G005082F00AtanMagnitude = q11EdgeS002G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082F00AtanMagnitude q11EdgeS002G005082F00AtanReduced q11EdgeS002G005082F00AtanShifted q11EdgeS002G005082F00AtanPositive
    q11EdgeS002G005082F00AtanReduced_exact q11EdgeS002G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00AtanMagnitude = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (1 : Int) * 10025901670000000000 < (193860574291383417863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183834672621383417862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082F00AtanShifted.lo = N3.frac (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7443a6b7c9a3f668
  have hBridge24 : q11EdgeS002G005082F00AtanShifted.hi = N3.frac (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6132a980fc8fa1ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (975217735420826570530051895451802278683431039204316974229881854957265034796376166103367628470989597138404556811454284196220922476343390893352529707638614111 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F00AtanShifted.hi) = N3.frac (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (975217735403661090327181770611135916919046927702578998576619159174638659974319586195026337530638817130129262088070183456140457426823511853401828969378584481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F00AtanShifted.lo) = N3.frac (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082F00AtanPositive.lo = N3.frac (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cdfb5d8c5738daa
  have hBridge46 : q11EdgeS002G005082F00AtanPositive.hi = N3.frac (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c479f4ca2579d8a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F00AtanShifted.hi) = q11EdgeS002G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F00AtanShifted.lo) = q11EdgeS002G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082F00AtanValue_exact : atanI q11EdgeS002G005082F00AtanArgument = q11EdgeS002G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082F00AtanArgument q11EdgeS002G005082F00AtanMagnitude q11EdgeS002G005082F00AtanPositive q11EdgeS002G005082F00AtanValue
    q11EdgeS002G005082F00AtanMagnitude_exact q11EdgeS002G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00AtanArgument = N3.frac (193860574291383417863) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (0 : Int) * 10025901670000000000 ≤ (193860574291383417863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193860574291383417863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F00AtanPositive.lo = N3.frac (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cdfb5d8c5738daa
  have hBridge10 : q11EdgeS002G005082F00AtanPositive.hi = N3.frac (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c479f4ca2579d8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670295917520 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356270245854436927911886054712722832601662643636598093468467667191826180231267520637805323499068444880703137827596901330916538436045233180378748790467665742201263275114496 rfl
  have hInt13 : (546862405338451566693026503528898386882519587757655125043229666198419283343506659493172607127854656462946735009494737179734658685915254425577932327747125900128568596976221 : Int) * 1099511627776 < ((1670295917520 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3714812574961779448329106160322098578998100904441587787086189438765486905081515799491798836918744471986536700054327669596623969007031297373164113007534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G005082F00AtanPositive.lo) = N3.frac (1670295917520) 1099511627776 := root129_rdn_cert (1670295917520 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670295917522 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356271400788171888893935526421396801027506578087641065879891712533001601495977907237236859076535238012367010397852745744137743316705711925524124284569407210190240871350271 rfl
  have hInt17 : (546862405338778972246791572498578842214448229165309724539931590064683487006857956682902509641933595172512739029442344725697029502887919884544401580977603241766290563837347 : Int) * 1099511627776 ≤ (1670295917522 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3713657641226818466279634451648130153154166453398615375662144097590065640371129200060263259451951340322664129798483256375419088346552552227788618905792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G005082F00AtanPositive.hi) = N3.frac (1670295917522) 1099511627776 := root129_rup_cert (1670295917522 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082F00AtanValue.lo = N3.frac (104393494845) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G005082F00AtanValue.hi = N3.frac (835147958761) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670295917520 : Int) * 68719476736 = (104393494845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082F00AtanPositive.lo) = q11EdgeS002G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670295917522 : Int) * 549755813888 = (835147958761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082F00AtanPositive.hi) = q11EdgeS002G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082F00 : EV := ⟨⟨((455345843857 : Rat) / 1099511627776), ((455345843861 : Rat) / 1099511627776)⟩, ⟨((1170392918531 : Rat) / 1099511627776), ((292598229633 : Rat) / 274877906944)⟩, ⟨((104393494845 : Rat) / 68719476736), ((835147958761 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082F00AtU_exact : edge q11EdgeS002G005082F00U q11EdgeS002G005082Y = q11EdgeS002G005082F00 := by
  refine q11Edge082_exact q11EdgeS002G005082F00U q11EdgeS002G005082Y q11EdgeS002G005082F00LogArgument q11EdgeS002G005082F00AtanArgument q11EdgeS002G005082F00LogValue q11EdgeS002G005082F00AtanValue q11EdgeS002G005082F00
    q11EdgeS002G005082F00LogArgument_exact q11EdgeS002G005082F00AtanArgument_exact q11EdgeS002G005082F00LogValue_exact q11EdgeS002G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F00U = N3.frac (581581722874150253589) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (581581722874150253589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581581722874150253589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082F00LogValue.lo = N3.frac (1170392918531) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G005082F00LogValue.hi = N3.frac (292598229633) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1170392918531 : Int) * (1099511627776 : Int) = (1170392918531 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) = N3.frac (1170392918531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (292598229633 : Int) * (274877906944 : Int) = (292598229633 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) = N3.frac (292598229633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082F00AtanValue.lo = N3.frac (104393494845) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G005082F00AtanValue.hi = N3.frac (835147958761) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1170392918531 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70881290755 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (70881290755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44170143675073275309573799936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581581722874150253589 : Int) * (70881290755 : Int) * (44170143675073275309573799936000 : Int) = (8244652639367295679639778253939 : Int) * 200862558245140805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (8244652639367295679639778253939) (44170143675073275309573799936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (104393494845 : Int) * (21567452966344372709752832 : Int) = (4906119910798227614765625 : Int) * 40172511649028161 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.lo) = N3.frac (4906119910798227614765625) (21567452966344372709752832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44170143675073275309573799936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3397703359621021177659523072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8244652639367295679639778253939 : Int) * 21567452966344372709752832 + (4906119910798227614765625 : Int) * 44170143675073275309573799936000) * (3397703359621021177659523072000 : Int) = (1407106632052466602667675250303 : Int) * 44170143675073275309573799936000 * 21567452966344372709752832 := rfl
  have hBridge57 : ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.lo)) = N3.frac (1407106632052466602667675250303) (3397703359621021177659523072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((292598229633 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17720322689 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (17720322689) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581581722874150253589 : Int) * (17720322689 : Int) * (55212679593841594136967249920000 : Int) = (10305815799354515030268260380821 : Int) * 200862558245140805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (10305815799354515030268260380821) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (835147958761 : Int) * (172539623730754981678022656 : Int) = (39248959286432817332203125 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.hi) = N3.frac (39248959286432817332203125) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10305815799354515030268260380821 : Int) * 172539623730754981678022656 + (39248959286432817332203125 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (22865482771013016576573260380821 : Int) * 55212679593841594136967249920000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.hi)) = N3.frac (22865482771013016576573260380821) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3397703359621021177659523072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (455345843857 : Int) * 3397703359621021177659523072000 ≤ (1407106632052466602667675250303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14822277568788986398798512128 rfl
  have hInt80 : (1407106632052466602667675250303 : Int) * 1099511627776 < ((455345843857 : Int)+1) * 3397703359621021177659523072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3382881082052232191260724559871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.lo))) = N3.frac (455345843857) 1099511627776 := root129_rdn_cert (455345843857 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((455345843861 : Int)-1) * 55212679593841594136967249920000 < (22865482771013016576573260380821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11002183127155633426069870084095 rfl
  have hInt84 : (22865482771013016576573260380821 : Int) * 1099511627776 ≤ (455345843861 : Int) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44210496466685960710897379835904 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.hi))) = N3.frac (455345843861) 1099511627776 := root129_rup_cert (455345843861 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082F00.g.lo = N3.frac (455345843857) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (455345843857 : Int) * 1099511627776 = (455345843857 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.lo))) = q11EdgeS002G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082F00.g.hi = N3.frac (455345843861) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (455345843861 : Int) * 1099511627776 = (455345843861 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F00AtanValue.hi))) = q11EdgeS002G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082F00.l.lo = N3.frac (1170392918531) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1170392918531 : Int) * 1099511627776 = (1170392918531 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.lo) = q11EdgeS002G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082F00.l.hi = N3.frac (292598229633) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (292598229633 : Int) * 274877906944 = (292598229633 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F00LogValue.hi) = q11EdgeS002G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082F00.a.lo = N3.frac (104393494845) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104393494845 : Int) * 68719476736 = (104393494845 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G005082F00AtanValue.lo = q11EdgeS002G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082F00.a.hi = N3.frac (835147958761) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835147958761 : Int) * 549755813888 = (835147958761 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082F00AtanValue.hi = q11EdgeS002G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082F00_exact : edge (q11EdgeS002G005082X + frequencyEdge 0) q11EdgeS002G005082Y = q11EdgeS002G005082F00 := by
  rw [q11EdgeS002G005082F00U_exact]
  exact q11EdgeS002G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
