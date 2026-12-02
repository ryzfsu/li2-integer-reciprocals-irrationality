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
def q11EdgeS002G005082P00U : Rat := ((430934804190294649839 : Rat) / 200862558245140805000)
def q11EdgeS002G005082P00LogArgument : Rat := ((186609473801196170397548246869347622725921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082P00AtanArgument : Rat := ((143644934730098216613 : Rat) / 10025901670000000000)
theorem q11EdgeS002G005082P00U_exact : q11EdgeS002G005082X - pinnedEdge 0 = q11EdgeS002G005082P00U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (8 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (430934804190294649839 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 0) = N3.frac (430934804190294649839) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P00U = N3.frac (430934804190294649839) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (430934804190294649839 : Int) * 200862558245140805000 = (430934804190294649839 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 0) = q11EdgeS002G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P00LogArgument_exact : q11EdgeS002G005082P00U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P00LogArgument := by
  have hBridge1 : q11EdgeS002G005082P00U = N3.frac (430934804190294649839) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (430934804190294649839 : Int) * (430934804190294649839 : Int) * (40345767304782582385052394276048025000000 : Int) = (185704805462527591297448246869347622725921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082P00U * q11EdgeS002G005082P00U) = N3.frac (185704805462527591297448246869347622725921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00U ^ 2) = (q11EdgeS002G005082P00U * q11EdgeS002G005082P00U) := pow_two q11EdgeS002G005082P00U
  have hBridge8 : (q11EdgeS002G005082P00U ^ 2) = N3.frac (185704805462527591297448246869347622725921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185704805462527591297448246869347622725921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P00U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P00LogArgument = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 = (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P00U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P00AtanArgument_exact : q11EdgeS002G005082P00U / q11EdgeS002G005082Y = q11EdgeS002G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P00U = N3.frac (430934804190294649839) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (430934804190294649839 : Int) * 40172511649028161 * (10025901670000000000 : Int) = (143644934730098216613 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P00U / q11EdgeS002G005082Y) = N3.frac (143644934730098216613) (10025901670000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P00AtanArgument = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hInt10 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143644934730098216613 : Int) * 10025901670000000000 = (143644934730098216613 : Int) * 10025901670000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P00U / q11EdgeS002G005082Y) = q11EdgeS002G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P00LogK : Int := 2
def q11EdgeS002G005082P00LogDown : Rat := ((1271380494189 : Rat) / 1099511627776)
def q11EdgeS002G005082P00LogUp : Rat := ((635690247095 : Rat) / 549755813888)
def q11EdgeS002G005082P00LogY : Rat := ((171868866413 : Rat) / 2370892121965)
theorem q11EdgeS002G005082P00LogK_exact : logRed q11EdgeS002G005082P00LogArgument = q11EdgeS002G005082P00LogK := by
  have hBridge1 : q11EdgeS002G005082P00LogArgument = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9410288734974135341417914313315402192481 : Int) * 186609473801196170397548246869347622725921 + (-43524987785836099877445577605855769983086 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P00LogArgument.num = (186609473801196170397548246869347622725921 : Int) ∧ q11EdgeS002G005082P00LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (9410288734974135341417914313315402192481) (-43524987785836099877445577605855769983086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186609473801196170397548246869347622725921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186609473801196170397548246869347622725921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186609473801196170397548246869347622725921 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (186609473801196170397548246869347622725921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P00LogArgument / pow2z (3 : Int)) = N3.frac (186609473801196170397548246869347622725921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (186609473801196170397548246869347622725921 : Int) * 3 ≤ (4 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731236132349454125129031876225493931822237 rfl
  have hBridge42 : (q11EdgeS002G005082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (322766138438260659080419154208384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322766138438260659080419154208384199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186609473801196170397548246869347622725921 : Int) * 3 < (2 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85703855472932806968193567808725531822236 rfl
  have hBridge46 : (q11EdgeS002G005082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186609473801196170397548246869347622725921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G005082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS002G005082P00LogDown_exact : rdn (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK) = q11EdgeS002G005082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogArgument = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186609473801196170397548246869347622725921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK) = N3.frac (186609473801196170397548246869347622725921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271380494189 : Int) * 161383069219130329540209577104192100000000 ≤ (186609473801196170397548246869347622725921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20514826075660669453049020983622118781696 rfl
  have hInt18 : (186609473801196170397548246869347622725921 : Int) * 1099511627776 < ((1271380494189 : Int)+1) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140868243143469660087160556120569981218303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK)) = N3.frac (1271380494189) 1099511627776 := root129_rdn_cert (1271380494189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P00LogDown = N3.frac (1271380494189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271380494189 : Int) * 1099511627776 = (1271380494189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK)) = q11EdgeS002G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P00LogUp_exact : rup (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK) = q11EdgeS002G005082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogArgument = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186609473801196170397548246869347622725921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (186609473801196170397548246869347622725921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK) = N3.frac (186609473801196170397548246869347622725921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271380494190 : Int)-1) * 161383069219130329540209577104192100000000 < (186609473801196170397548246869347622725921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20514826075660669453049020983622118781695 rfl
  have hInt18 : (186609473801196170397548246869347622725921 : Int) * 1099511627776 ≤ (1271380494190 : Int) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140868243143469660087160556120569981218304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK)) = N3.frac (1271380494190) 1099511627776 := root129_rup_cert (1271380494190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P00LogUp = N3.frac (635690247095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271380494190 : Int) * 549755813888 = (635690247095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P00LogArgument / pow2z q11EdgeS002G005082P00LogK)) = q11EdgeS002G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P00LogY_exact : logCoordinate q11EdgeS002G005082P00LogDown = q11EdgeS002G005082P00LogY := by
  have hBridge1 : q11EdgeS002G005082P00LogDown = N3.frac (1271380494189) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1271380494189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (171868866413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P00LogDown - (1 : Rat)) = N3.frac (171868866413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1271380494189 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2370892121965 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P00LogDown + (1 : Rat)) = N3.frac (2370892121965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171868866413 : Int) * 1099511627776 * (2370892121965 : Int) = (171868866413 : Int) * 1099511627776 * (2370892121965 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P00LogDown - (1 : Rat)) / (q11EdgeS002G005082P00LogDown + (1 : Rat))) = N3.frac (171868866413) (2370892121965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P00LogDown = ((q11EdgeS002G005082P00LogDown - (1 : Rat)) / (q11EdgeS002G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P00LogDown = N3.frac (171868866413) (2370892121965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt23 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171868866413 : Int) * 2370892121965 = (171868866413 : Int) * 2370892121965 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P00LogDown = q11EdgeS002G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P00LogH0 : Rat := ((3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812 : Rat) / 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125)
def q11EdgeS002G005082P00LogH1 : Rat := ((231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423 : Rat) / 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125)
def q11EdgeS002G005082P00LogH2 : Rat := ((24709716039833746034663789406596799436124047831672141183687407913295079303392 : Rat) / 123084678640437710532687121035058904234857624798108301021216416712199755578125)
def q11EdgeS002G005082P00LogH3 : Rat := ((3140952743641185192597711731722004670545254548843743 : Rat) / 21896787762634554899696573851450583502394585600933125)
def q11EdgeS002G005082P00LogH4 : Rat := ((62098274159131511545452596 : Rat) / 556491815945574343110661275)
def q11EdgeS002G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P00LogP1 : Rat := ((29538907242089639486569 : Rat) / 5621129453995700435461225)
def q11EdgeS002G005082P00LogP2 : Rat := ((872547041056775751521972426902948353931391761 : Rat) / 31597096338578001298263454331097523091478478500625)
def q11EdgeS002G005082P00LogP3 : Rat := ((25774086110135879248570013384712815491765722433380766812107636758009 : Rat) / 177611368889520505819173334826924825735725288308958587332202621518325765625)
def q11EdgeS002G005082P00LogP4 : Rat := ((761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121 : Rat) / 998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625)
def q11EdgeS002G005082P00LogP5 : Rat := ((22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849 : Rat) / 5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625)
def q11EdgeS002G005082P00LogP6 : Rat := ((664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081 : Rat) / 31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625)
theorem q11EdgeS002G005082P00LogH6_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 6 0 = q11EdgeS002G005082P00LogH6 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P00LogH5_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 5 1 = q11EdgeS002G005082P00LogH5 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5621129453995700435461225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH6)) = q11EdgeS002G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 5 0 q11EdgeS002G005082P00LogH6 q11EdgeS002G005082P00LogH5 q11EdgeS002G005082P00LogH6_exact hBridge32
theorem q11EdgeS002G005082P00LogH4_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 4 2 = q11EdgeS002G005082P00LogH4 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH4 = N3.frac (62098274159131511545452596) (556491815945574343110661275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61832423993952704790073475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (1 : Int) * (61832423993952704790073475 : Int) = (29538907242089639486569 : Int) * 5621129453995700435461225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH5) = N3.frac (29538907242089639486569) (61832423993952704790073475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61832423993952704790073475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556491815945574343110661275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61832423993952704790073475 + (29538907242089639486569 : Int) * 9) * (556491815945574343110661275 : Int) = (62098274159131511545452596 : Int) * 9 * 61832423993952704790073475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH5)) = N3.frac (62098274159131511545452596) (556491815945574343110661275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556491815945574343110661275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556491815945574343110661275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62098274159131511545452596 : Int) * 556491815945574343110661275 = (62098274159131511545452596 : Int) * 556491815945574343110661275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH5)) = q11EdgeS002G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 4 1 q11EdgeS002G005082P00LogH5 q11EdgeS002G005082P00LogH4 q11EdgeS002G005082P00LogH5_exact hBridge32
theorem q11EdgeS002G005082P00LogH3_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 3 3 = q11EdgeS002G005082P00LogH3 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH3 = N3.frac (3140952743641185192597711731722004670545254548843743) (21896787762634554899696573851450583502394585600933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH4 = N3.frac (62098274159131511545452596) (556491815945574343110661275) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556491815945574343110661275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3128112537519222128528081978778654786056369371561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (62098274159131511545452596 : Int) * (3128112537519222128528081978778654786056369371561875 : Int) = (1834315160280437724232821849049983498412168183124 : Int) * 5621129453995700435461225 * 556491815945574343110661275 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH4) = N3.frac (1834315160280437724232821849049983498412168183124) (3128112537519222128528081978778654786056369371561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3128112537519222128528081978778654786056369371561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21896787762634554899696573851450583502394585600933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3128112537519222128528081978778654786056369371561875 + (1834315160280437724232821849049983498412168183124 : Int) * 7) * (21896787762634554899696573851450583502394585600933125 : Int) = (3140952743641185192597711731722004670545254548843743 : Int) * 7 * 3128112537519222128528081978778654786056369371561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH4)) = N3.frac (3140952743641185192597711731722004670545254548843743) (21896787762634554899696573851450583502394585600933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21896787762634554899696573851450583502394585600933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21896787762634554899696573851450583502394585600933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3140952743641185192597711731722004670545254548843743 : Int) * 21896787762634554899696573851450583502394585600933125 = (3140952743641185192597711731722004670545254548843743 : Int) * 21896787762634554899696573851450583502394585600933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH4)) = q11EdgeS002G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 3 2 q11EdgeS002G005082P00LogH4 q11EdgeS002G005082P00LogH3 q11EdgeS002G005082P00LogH4_exact hBridge32
theorem q11EdgeS002G005082P00LogH2_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 2 4 = q11EdgeS002G005082P00LogH2 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH2 = N3.frac (24709716039833746034663789406596799436124047831672141183687407913295079303392) (123084678640437710532687121035058904234857624798108301021216416712199755578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH3 = N3.frac (3140952743641185192597711731722004670545254548843743) (21896787762634554899696573851450583502394585600933125) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21896787762634554899696573851450583502394585600933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (3140952743641185192597711731722004670545254548843743 : Int) * (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) = (92780311746203928126365199585018589152522872050480979444124570855128187767 : Int) * 5621129453995700435461225 * 21896787762634554899696573851450583502394585600933125 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH3) = N3.frac (92780311746203928126365199585018589152522872050480979444124570855128187767) (123084678640437710532687121035058904234857624798108301021216416712199755578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123084678640437710532687121035058904234857624798108301021216416712199755578125 + (92780311746203928126365199585018589152522872050480979444124570855128187767 : Int) * 5) * (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) = (24709716039833746034663789406596799436124047831672141183687407913295079303392 : Int) * 5 * 123084678640437710532687121035058904234857624798108301021216416712199755578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH3)) = N3.frac (24709716039833746034663789406596799436124047831672141183687407913295079303392) (123084678640437710532687121035058904234857624798108301021216416712199755578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24709716039833746034663789406596799436124047831672141183687407913295079303392 : Int) * 123084678640437710532687121035058904234857624798108301021216416712199755578125 = (24709716039833746034663789406596799436124047831672141183687407913295079303392 : Int) * 123084678640437710532687121035058904234857624798108301021216416712199755578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH3)) = q11EdgeS002G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 2 3 q11EdgeS002G005082P00LogH3 q11EdgeS002G005082P00LogH2 q11EdgeS002G005082P00LogH3_exact hBridge32
theorem q11EdgeS002G005082P00LogH1_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 1 5 = q11EdgeS002G005082P00LogH1 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH1 = N3.frac (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423) (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH2 = N3.frac (24709716039833746034663789406596799436124047831672141183687407913295079303392) (123084678640437710532687121035058904234857624798108301021216416712199755578125) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123084678640437710532687121035058904234857624798108301021216416712199755578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (24709716039833746034663789406596799436124047831672141183687407913295079303392 : Int) * (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) = (729898010079023567478395472884352283196689431188387436539495514346686745281468502542614197060142048 : Int) * 5621129453995700435461225 * 123084678640437710532687121035058904234857624798108301021216416712199755578125 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH2) = N3.frac (729898010079023567478395472884352283196689431188387436539495514346686745281468502542614197060142048) (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 + (729898010079023567478395472884352283196689431188387436539495514346686745281468502542614197060142048 : Int) * 3) * (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) = (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423 : Int) * 3 * 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH2)) = N3.frac (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423) (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423 : Int) * 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 = (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423 : Int) * 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH2)) = q11EdgeS002G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 1 4 q11EdgeS002G005082P00LogH2 q11EdgeS002G005082P00LogH1 q11EdgeS002G005082P00LogH2_exact hBridge32
theorem q11EdgeS002G005082P00LogH0_exact : hsum (q11EdgeS002G005082P00LogY ^ 2) 0 6 = q11EdgeS002G005082P00LogH0 := by
  have hBridge1 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt2 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge6 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge8 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P00LogH0 = N3.frac (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812) (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P00LogH1 = N3.frac (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423) (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125) := rfl
  have hInt19 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29538907242089639486569 : Int) * (231354868823865650103499949858778346735999703634833678048011164970850387407810997919123304614025376423 : Int) * (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) = (6833970010193983605933922380199217720888066842867831926380656078618242794458660480378989233627867946805334578824894677762687 : Int) * 5621129453995700435461225 * 691874912441359879608064663157681983358409042610935871834415008369511101987588588249742071250895703125 := rfl
  have hBridge23 : ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH1) = N3.frac (6833970010193983605933922380199217720888066842867831926380656078618242794458660480378989233627867946805334578824894677762687) (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 + (6833970010193983605933922380199217720888066842867831926380656078618242794458660480378989233627867946805334578824894677762687 : Int) * 1) * (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) = (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812 : Int) * 1 * 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH1)) = N3.frac (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812) (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812 : Int) * 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 = (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812 : Int) * 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P00LogY ^ 2) * q11EdgeS002G005082P00LogH1)) = q11EdgeS002G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 0 5 q11EdgeS002G005082P00LogH1 q11EdgeS002G005082P00LogH0 q11EdgeS002G005082P00LogH1_exact hBridge32
theorem q11EdgeS002G005082P00LogP0_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P00LogP0 := by
  have hBridge1 : q11EdgeS002G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P00LogP1_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P00LogP1 := by
  have hBridge1 : q11EdgeS002G005082P00LogP1 = N3.frac (29538907242089639486569) (5621129453995700435461225) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29538907242089639486569 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 1 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP0 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29538907242089639486569 : Int) * 5621129453995700435461225 = (29538907242089639486569 : Int) * 5621129453995700435461225 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP0 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 0 q11EdgeS002G005082P00LogP0 q11EdgeS002G005082P00LogP1 q11EdgeS002G005082P00LogP0_exact hBridge19
theorem q11EdgeS002G005082P00LogP2_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P00LogP2 := by
  have hBridge1 : q11EdgeS002G005082P00LogP2 = N3.frac (872547041056775751521972426902948353931391761) (31597096338578001298263454331097523091478478500625) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP1 = N3.frac (29538907242089639486569) (5621129453995700435461225) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31597096338578001298263454331097523091478478500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29538907242089639486569 : Int) * (29538907242089639486569 : Int) * (31597096338578001298263454331097523091478478500625 : Int) = (872547041056775751521972426902948353931391761 : Int) * 5621129453995700435461225 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP1 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (872547041056775751521972426902948353931391761) (31597096338578001298263454331097523091478478500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31597096338578001298263454331097523091478478500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31597096338578001298263454331097523091478478500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872547041056775751521972426902948353931391761 : Int) * 31597096338578001298263454331097523091478478500625 = (872547041056775751521972426902948353931391761 : Int) * 31597096338578001298263454331097523091478478500625 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP1 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 1 q11EdgeS002G005082P00LogP1 q11EdgeS002G005082P00LogP2 q11EdgeS002G005082P00LogP1_exact hBridge19
theorem q11EdgeS002G005082P00LogP3_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P00LogP3 := by
  have hBridge1 : q11EdgeS002G005082P00LogP3 = N3.frac (25774086110135879248570013384712815491765722433380766812107636758009) (177611368889520505819173334826924825735725288308958587332202621518325765625) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP2 = N3.frac (872547041056775751521972426902948353931391761) (31597096338578001298263454331097523091478478500625) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (31597096338578001298263454331097523091478478500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177611368889520505819173334826924825735725288308958587332202621518325765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872547041056775751521972426902948353931391761 : Int) * (29538907242089639486569 : Int) * (177611368889520505819173334826924825735725288308958587332202621518325765625 : Int) = (25774086110135879248570013384712815491765722433380766812107636758009 : Int) * 31597096338578001298263454331097523091478478500625 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP2 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (25774086110135879248570013384712815491765722433380766812107636758009) (177611368889520505819173334826924825735725288308958587332202621518325765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177611368889520505819173334826924825735725288308958587332202621518325765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177611368889520505819173334826924825735725288308958587332202621518325765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25774086110135879248570013384712815491765722433380766812107636758009 : Int) * 177611368889520505819173334826924825735725288308958587332202621518325765625 = (25774086110135879248570013384712815491765722433380766812107636758009 : Int) * 177611368889520505819173334826924825735725288308958587332202621518325765625 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP2 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 2 q11EdgeS002G005082P00LogP2 q11EdgeS002G005082P00LogP3 q11EdgeS002G005082P00LogP2_exact hBridge19
theorem q11EdgeS002G005082P00LogP4_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P00LogP4 := by
  have hBridge1 : q11EdgeS002G005082P00LogP4 = N3.frac (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121) (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP3 = N3.frac (25774086110135879248570013384712815491765722433380766812107636758009) (177611368889520505819173334826924825735725288308958587332202621518325765625) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (177611368889520505819173334826924825735725288308958587332202621518325765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25774086110135879248570013384712815491765722433380766812107636758009 : Int) * (29538907242089639486569 : Int) * (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 : Int) = (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121 : Int) * 177611368889520505819173334826924825735725288308958587332202621518325765625 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP3 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121) (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121 : Int) * 998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 = (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121 : Int) * 998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP3 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 3 q11EdgeS002G005082P00LogP3 q11EdgeS002G005082P00LogP4 q11EdgeS002G005082P00LogP3_exact hBridge19
theorem q11EdgeS002G005082P00LogP5_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P00LogP5 := by
  have hBridge1 : q11EdgeS002G005082P00LogP5 = N3.frac (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849) (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP4 = N3.frac (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121) (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761338338856934708985320061116397515147183404408949303935841141958574295052929878458681121 : Int) * (29538907242089639486569 : Int) * (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 : Int) = (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849 : Int) * 998376497029379335653772962709497811483995732483312946370007227084431604599694932539310348125390625 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP4 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849) (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849 : Int) * 5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 = (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849 : Int) * 5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP4 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 4 q11EdgeS002G005082P00LogP4 q11EdgeS002G005082P00LogP5 q11EdgeS002G005082P00LogP4_exact hBridge19
theorem q11EdgeS002G005082P00LogP6_exact : (q11EdgeS002G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P00LogP6 := by
  have hBridge1 : q11EdgeS002G005082P00LogP6 = N3.frac (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081) (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625) := rfl
  have hBridge2 : q11EdgeS002G005082P00LogP5 = N3.frac (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849) (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625) := rfl
  have hBridge3 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hInt4 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge8 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge10 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge9.trans hBridge8
  have hInt11 : (5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22489102571341604654968064194657636686368550134602428244478972718075239039016348402997101313859774030767333363849 : Int) * (29538907242089639486569 : Int) * (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 : Int) = (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081 : Int) * 5612003533628895102799401623394277063419727234240109908330141322643521691030014373851246690183497842806474420171555166015625 * 5621129453995700435461225 := rfl
  have hBridge15 : (q11EdgeS002G005082P00LogP5 * (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081) (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081 : Int) * 31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 = (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081 : Int) * 31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 := rfl
  have hBridge19 : (q11EdgeS002G005082P00LogP5 * (q11EdgeS002G005082P00LogY ^ 2)) = q11EdgeS002G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00LogY ^ 2) 5 q11EdgeS002G005082P00LogP5 q11EdgeS002G005082P00LogP6 q11EdgeS002G005082P00LogP5_exact hBridge19
def q11EdgeS002G005082P00LogPositive : QI := ⟨((1683936767387 : Rat) / 1099511627776), ((1683936767389 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P00LogPositive_exact : logPos q11EdgeS002G005082P00LogArgument q11EdgeS002G005082P00LogK = q11EdgeS002G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P00LogArgument q11EdgeS002G005082P00LogK q11EdgeS002G005082P00LogDown q11EdgeS002G005082P00LogUp q11EdgeS002G005082P00LogY q11EdgeS002G005082P00LogH0 q11EdgeS002G005082P00LogP6 q11EdgeS002G005082P00LogPositive
    q11EdgeS002G005082P00LogDown_exact q11EdgeS002G005082P00LogUp_exact q11EdgeS002G005082P00LogY_exact q11EdgeS002G005082P00LogH0_exact q11EdgeS002G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00LogDown = N3.frac (1271380494189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082P00LogUp = N3.frac (635690247095) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082P00LogY = N3.frac (171868866413) (2370892121965) := rfl
  have hBridge7 : q11EdgeS002G005082P00LogH0 = N3.frac (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812) (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125) := rfl
  have hBridge8 : q11EdgeS002G005082P00LogP6 = N3.frac (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081) (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1271380494189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271380494188 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2370892121965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370892121964 rfl
  have hInt15 : (0 : Int) * 2370892121965 ≤ (171868866413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171868866413 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171868866413 : Int) * (3895952418815018289845919247392433222670759040171263998399168592670578774678258621559292945530791873011692107757712624726590812 : Int) * (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) = (669592925820722606215680009483275604134223768556507072782222952703964914340570858084239641014164953800752570855296712069578036916541197356 : Int) * 2370892121965 * 3889118448804824306239985325012234004949870973328396166472787936591960531883799961078913956297164005064886773178887730048828125 := rfl
  have hBridge21 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0) = N3.frac (669592925820722606215680009483275604134223768556507072782222952703964914340570858084239641014164953800752570855296712069578036916541197356) (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (669592925820722606215680009483275604134223768556507072782222952703964914340570858084239641014164953800752570855296712069578036916541197356 : Int) * (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) = (1339185851641445212431360018966551208268447537113014145564445905407929828681141716168479282028329907601505141710593424139156073833082394712 : Int) * 1 * 9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) = N3.frac (1339185851641445212431360018966551208268447537113014145564445905407929828681141716168479282028329907601505141710593424139156073833082394712) (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74791684809997473010412918650416795788320339370755586255892743955432912915367156163955238626809638248283377686380429120546395614072243313345298453255362548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171868866413 : Int) * (664303514812699259006429701853073279695077791277348757776799971247448861873845957211055580934622077352486379786207790466290688025644081 : Int) * (74791684809997473010412918650416795788320339370755586255892743955432912915367156163955238626809638248283377686380429120546395614072243313345298453255362548828125 : Int) = (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 2370892121965 * 31545798358809332596437403528262305690773019519920882312961675460148402128130379033095375013004483033048997828901278050034340763575005560742431640625 := rfl
  have hBridge31 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) = N3.frac (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453) (74791684809997473010412918650416795788320339370755586255892743955432912915367156163955238626809638248283377686380429120546395614072243313345298453255362548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2370892121965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (171868866413 : Int) * (171868866413 : Int) * (5621129453995700435461225 : Int) = (29538907242089639486569 : Int) * 2370892121965 * 2370892121965 := rfl
  have hBridge36 : (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) = N3.frac (29538907242089639486569) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G005082P00LogY ^ 2) = (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogY) := pow_two q11EdgeS002G005082P00LogY
  have hBridge38 : (q11EdgeS002G005082P00LogY ^ 2) = N3.frac (29538907242089639486569) (5621129453995700435461225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5621129453995700435461225 - (29538907242089639486569 : Int) * 1) * (5621129453995700435461225 : Int) = (5591590546753610795974656 : Int) * 1 * 5621129453995700435461225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2)) = N3.frac (5591590546753610795974656) (5621129453995700435461225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74791684809997473010412918650416795788320339370755586255892743955432912915367156163955238626809638248283377686380429120546395614072243313345298453255362548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5621129453995700435461225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74398656209933531147392707257138362440630317805022269398984936085772262049525060647880682018265906505512247920121438799038092760022587346223649678950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5591590546753610795974656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 5621129453995700435461225 * (74398656209933531147392707257138362440630317805022269398984936085772262049525060647880682018265906505512247920121438799038092760022587346223649678950400000000000 : Int) = (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 74791684809997473010412918650416795788320339370755586255892743955432912915367156163955238626809638248283377686380429120546395614072243313345298453255362548828125 * (5591590546753610795974656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))) = N3.frac (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453) (74398656209933531147392707257138362440630317805022269398984936085772262049525060647880682018265906505512247920121438799038092760022587346223649678950400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74398656209933531147392707257138362440630317805022269398984936085772262049525060647880682018265906505512247920121438799038092760022587346223649678950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * (37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 : Int) = (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 1 * 74398656209933531147392707257138362440630317805022269398984936085772262049525060647880682018265906505512247920121438799038092760022587346223649678950400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2)))) = N3.frac (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453) (37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G005082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G005082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((635690247095 : Int) * 1099511627776 - (1271380494189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271380494189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1271380494189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1271380494189 : Int) = (1 : Int) * 1099511627776 * (1271380494189 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) / q11EdgeS002G005082P00LogDown) = N3.frac (1) (1271380494189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1339185851641445212431360018966551208268447537113014145564445905407929828681141716168479282028329907601505141710593424139156073833082394712 : Int) * 37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 - (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625) * (8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000 : Int) = (1248029824730721717219347841843177709939670823335844527939532391371831328654154054958500709543373629020055438883849567462177520002631880359542384518237131258750869 : Int) * 9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 * 37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) = N3.frac (1248029824730721717219347841843177709939670823335844527939532391371831328654154054958500709543373629020055438883849567462177520002631880359542384518237131258750869) (8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1248029824730721717219347841843177709939670823335844527939532391371831328654154054958500709543373629020055438883849567462177520002631880359542384518237131258750869 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000) * (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Int) = (128520696924549095272450654977832388620373691360255989705128906694020939183844247726555917004684624208466920283877873318629135739633013197712224214915735276822377779227117 : Int) * 8593044792247322847523857688199480861892801706480072115582760117906696266720144504830218773109712201386664634774026181288899713782608838488831537918771200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogK : Rat) * L2.lo)) = N3.frac (128520696924549095272450654977832388620373691360255989705128906694020939183844247726555917004684624208466920283877873318629135739633013197712224214915735276822377779227117) (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1339185851641445212431360018966551208268447537113014145564445905407929828681141716168479282028329907601505141710593424139156073833082394712 : Int) * 37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 + (114173092045030175662120153535861270061413110282689750283152329128950029408444919678447025686370671499135034320877730239510809239905281275673151453 : Int) * 9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625) * (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) = (249605964946154893037574529156866721890120878248522580159296598807292429006042325974417482219253014309184508426816433569606753102800506870682244151637298450944431 : Int) * 9220680291660099117550327797748715669580729905407521105918839580415967175797512528529970720663036442079907409174554778833968206342822265625 * 37199328104966765573696353628569181220315158902511134699492468042886131024762530323940341009132953252756123960060719399519046380011293673111824839475200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) = N3.frac (249605964946154893037574529156866721890120878248522580159296598807292429006042325974417482219253014309184508426816433569606753102800506870682244151637298450944431) (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271380494189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((249605964946154893037574529156866721890120878248522580159296598807292429006042325974417482219253014309184508426816433569606753102800506870682244151637298450944431 : Int) * 1271380494189 + (1 : Int) * 1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000) * (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) = (249605964947506659063799232892606356834988221138399127640061508945399348874736749563836483359415113208848219759673245108076736782986615677855234492593458450944431 : Int) * 1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 * 1271380494189 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) / q11EdgeS002G005082P00LogDown)) = N3.frac (249605964947506659063799232892606356834988221138399127640061508945399348874736749563836483359415113208848219759673245108076736782986615677855234492593458450944431) (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((249605964947506659063799232892606356834988221138399127640061508945399348874736749563836483359415113208848219759673245108076736782986615677855234492593458450944431 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000) * (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Int) = (128520696924615614589997866034515481588443203056862924001853132834334665355237755666951376963543435009578698579392874124107451102737009783574642060348307334175394860045843 : Int) * 1718608958449464569504771537639896172378560341296014423116552023581339253344028900966043754621942440277332926954805236257779942756521767697766307583754240000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) / q11EdgeS002G005082P00LogDown)) + ((q11EdgeS002G005082P00LogK : Rat) * L2.hi)) = N3.frac (128520696924615614589997866034515481588443203056862924001853132834334665355237755666951376963543435009578698579392874124107451102737009783574642060348307334175394860045843) (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683936767387 : Int) * 83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 ≤ (128520696924549095272450654977832388620373691360255989705128906694020939183844247726555917004684624208466920283877873318629135739633013197712224214915735276822377779227117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12129722993911675555440763283082440324700944526595515455854703758634988520011694371067682757705958447592531934983411737742511552444444019631327941022556860819371869601792 rfl
  have hInt114 : (128520696924549095272450654977832388620373691360255989705128906694020939183844247726555917004684624208466920283877873318629135739633013197712224214915735276822377779227117 : Int) * 1099511627776 < ((1683936767387 : Int)+1) * 83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71786730055378586627409409453240614967220947138248938797883188017797592209677216808914922448443574769074114888981687688906899714963845418736167546465443139180628130398207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogK : Rat) * L2.lo))) = N3.frac (1683936767387) 1099511627776 := root129_rdn_cert (1683936767387 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683936767389 : Int)-1) * 83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 < (128520696924615614589997866034515481588443203056862924001853132834334665355237755666951376963543435009578698579392874124107451102737009783574642060348307334175394860045843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352033059504082035243143247207382886540837502086729312391650007010689573316147716166132841578369458651180968431975467836878377769748595901902084163597256548542912135167 rfl
  have hInt118 : (128520696924615614589997866034515481588443203056862924001853132834334665355237755666951376963543435009578698579392874124107451102737009783574642060348307334175394860045843 : Int) * 1099511627776 ≤ (1683936767389 : Int) * 83916453049290262182850172736323055291921891664844454253737891776432580729688911179982605206149533216666646823965099426649411267408289438367495487488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82564419989786180147607029489115672405381054162757724941346241769421891156372763463816472364571163758015465855533123958812532889638540842465593403324402743451457087864832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) / q11EdgeS002G005082P00LogDown)) + ((q11EdgeS002G005082P00LogK : Rat) * L2.hi))) = N3.frac (1683936767389) 1099511627776 := root129_rup_cert (1683936767389 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G005082P00LogPositive.lo = N3.frac (1683936767387) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G005082P00LogPositive.hi = N3.frac (1683936767389) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683936767387 : Int) * 1099511627776 = (1683936767387 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogK : Rat) * L2.lo))) = q11EdgeS002G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683936767389 : Int) * 1099511627776 = (1683936767389 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P00LogY * q11EdgeS002G005082P00LogP6) / ((1 : Rat) - (q11EdgeS002G005082P00LogY ^ 2))))) + ((q11EdgeS002G005082P00LogUp - q11EdgeS002G005082P00LogDown) / q11EdgeS002G005082P00LogDown)) + ((q11EdgeS002G005082P00LogK : Rat) * L2.hi))) = q11EdgeS002G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G005082P00LogValue : QI := ⟨((1683936767387 : Rat) / 1099511627776), ((1683936767389 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P00LogValue_exact : logI q11EdgeS002G005082P00LogArgument = q11EdgeS002G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P00LogArgument q11EdgeS002G005082P00LogK q11EdgeS002G005082P00LogPositive q11EdgeS002G005082P00LogValue q11EdgeS002G005082P00LogK_exact q11EdgeS002G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00LogArgument = N3.frac (186609473801196170397548246869347622725921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (186609473801196170397548246869347622725921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186609473801196170397548246869347622725920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P00LogPositive.lo = N3.frac (1683936767387) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P00LogPositive.hi = N3.frac (1683936767389) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P00LogValue.lo = N3.frac (1683936767387) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P00LogValue.hi = N3.frac (1683936767389) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1683936767387 : Int) * 1099511627776 = (1683936767387 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P00LogPositive.lo = q11EdgeS002G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1683936767389 : Int) * 1099511627776 = (1683936767389 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P00LogPositive.hi = q11EdgeS002G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P00AtanMagnitude : Rat := ((143644934730098216613 : Rat) / 10025901670000000000)
def q11EdgeS002G005082P00AtanReduced : Rat := ((10025901670000000000 : Rat) / 143644934730098216613)
def q11EdgeS002G005082P00AtanRatio : Rat := ((10025901670000000000 : Rat) / 143644934730098216613)
def q11EdgeS002G005082P00AtanDown : Rat := ((38370985673 : Rat) / 549755813888)
def q11EdgeS002G005082P00AtanUp : Rat := ((76741971347 : Rat) / 1099511627776)
def q11EdgeS002G005082P00AtanIndex : Nat := 0
theorem q11EdgeS002G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P00AtanArgument = q11EdgeS002G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P00AtanArgument = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (0 : Int) * 10025901670000000000 ≤ (143644934730098216613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143644934730098216613 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P00AtanMagnitude = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143644934730098216613 : Int) * 10025901670000000000 = (143644934730098216613 : Int) * 10025901670000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P00AtanArgument = q11EdgeS002G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P00AtanMagnitude = q11EdgeS002G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P00AtanMagnitude = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt5 : (1 : Int) * 10025901670000000000 < (143644934730098216613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133619033060098216612 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10025901670000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10025901670000000000 * (143644934730098216613 : Int) = (10025901670000000000 : Int) * 1 * (143644934730098216613 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P00AtanMagnitude) = N3.frac (10025901670000000000) (143644934730098216613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P00AtanReduced = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hInt14 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10025901670000000000 : Int) * 143644934730098216613 = (10025901670000000000 : Int) * 143644934730098216613 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P00AtanMagnitude) = q11EdgeS002G005082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P00AtanIndex_exact : atIdx q11EdgeS002G005082P00AtanReduced = q11EdgeS002G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P00AtanReduced = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (143644934730098216613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143644934730098216612 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10025901670000000000 : Int) * 8 < (1 : Int) * 143644934730098216613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63437721370098216612 rfl
  have hBridge13 : q11EdgeS002G005082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P00AtanIndex]
theorem q11EdgeS002G005082P00AtanRatio_exact : (q11EdgeS002G005082P00AtanReduced - (q11EdgeS002G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P00AtanReduced * ((q11EdgeS002G005082P00AtanIndex : Rat) / 4)) = q11EdgeS002G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P00AtanReduced = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10025901670000000000 : Int) * 1 - (0 : Int) * 143644934730098216613) * (143644934730098216613 : Int) = (10025901670000000000 : Int) * 143644934730098216613 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P00AtanReduced - ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10025901670000000000) (143644934730098216613) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10025901670000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 143644934730098216613 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P00AtanReduced * ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P00AtanReduced * ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10025901670000000000 : Int) * 1 * (143644934730098216613 : Int) = (10025901670000000000 : Int) * 143644934730098216613 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P00AtanReduced - ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P00AtanReduced * ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10025901670000000000) (143644934730098216613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P00AtanRatio = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hInt35 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (143644934730098216613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10025901670000000000 : Int) * 143644934730098216613 = (10025901670000000000 : Int) * 143644934730098216613 := rfl
  have hBridge38 : ((q11EdgeS002G005082P00AtanReduced - ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P00AtanReduced * ((q11EdgeS002G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P00AtanDown_exact : rdn q11EdgeS002G005082P00AtanRatio = q11EdgeS002G005082P00AtanDown := by
  have hBridge1 : q11EdgeS002G005082P00AtanRatio = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hInt2 : 0 < (143644934730098216613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76741971346 : Int) * 143644934730098216613 ≤ (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48579202839452828902 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 < ((76741971346 : Int)+1) * 143644934730098216613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95065731890645387710 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P00AtanRatio) = N3.frac (76741971346) 1099511627776 := root129_rdn_cert (76741971346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76741971346 : Int) * 549755813888 = (38370985673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P00AtanRatio) = q11EdgeS002G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P00AtanUp_exact : rup q11EdgeS002G005082P00AtanRatio = q11EdgeS002G005082P00AtanUp := by
  have hBridge1 : q11EdgeS002G005082P00AtanRatio = N3.frac (10025901670000000000) (143644934730098216613) := rfl
  have hInt2 : 0 < (143644934730098216613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76741971347 : Int)-1) * 143644934730098216613 < (10025901670000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48579202839452828901 rfl
  have hInt4 : (10025901670000000000 : Int) * 1099511627776 ≤ (76741971347 : Int) * 143644934730098216613 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95065731890645387711 rfl
  have hBridge5 : (rup q11EdgeS002G005082P00AtanRatio) = N3.frac (76741971347) 1099511627776 := root129_rup_cert (76741971347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P00AtanUp = N3.frac (76741971347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76741971347 : Int) * 1099511627776 = (76741971347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P00AtanRatio) = q11EdgeS002G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P00AtanH0 : Rat := ((8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G005082P00AtanH1 : Rat := ((9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G005082P00AtanH2 : Rat := ((19065320286417193988237163597562786713794391628399064933025830240782933237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G005082P00AtanH3 : Rat := ((9008914089189455103971163610730701038559000251295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G005082P00AtanH4 : Rat := ((3311295011066572089075623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P00AtanP1 : Rat := ((1472332541517571262929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082P00AtanP2 : Rat := ((2167763112811590706661547357387920049659041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082P00AtanP3 : Rat := ((3191668173293930891419776949771048088543950317823691246212991089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082P00AtanP4 : Rat := ((4699196913266597336544509535512617326219592118206796705254868614336746835460353039681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082P00AtanP5 : Rat := ((6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082P00AtanP6 : Rat := ((10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082P00AtanH6_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 6 0 = q11EdgeS002G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P00AtanH5_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 5 1 = q11EdgeS002G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1472332541517571262929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH6)) = q11EdgeS002G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 5 0 q11EdgeS002G005082P00AtanH6 q11EdgeS002G005082P00AtanH5 q11EdgeS002G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8f11a21bce8aa33 : q11EdgeS002G005082P00AtanH4 = N3.frac (3311295011066572089075623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanH4_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 4 2 = q11EdgeS002G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH4 = N3.frac (3311295011066572089075623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8f11a21bce8aa33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1472332541517571262929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1472332541517571262929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH5) = N3.frac (-1472332541517571262929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1472332541517571262929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311295011066572089075623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH5)) = N3.frac (3311295011066572089075623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311295011066572089075623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311295011066572089075623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH5)) = q11EdgeS002G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 4 1 q11EdgeS002G005082P00AtanH5 q11EdgeS002G005082P00AtanH4 q11EdgeS002G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54a72bd3f03153d8 : q11EdgeS002G005082P00AtanH3 = N3.frac (9008914089189455103971163610730701038559000251295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanH3_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 3 3 = q11EdgeS002G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH3 = N3.frac (9008914089189455103971163610730701038559000251295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54a72bd3f03153d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH4 = N3.frac (3311295011066572089075623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8f11a21bce8aa33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1472332541517571262929 : Int) * (3311295011066572089075623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4875327399358100344876613100185735080297479767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH4) = N3.frac (-4875327399358100344876613100185735080297479767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4875327399358100344876613100185735080297479767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008914089189455103971163610730701038559000251295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH4)) = N3.frac (9008914089189455103971163610730701038559000251295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008914089189455103971163610730701038559000251295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008914089189455103971163610730701038559000251295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH4)) = q11EdgeS002G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 3 2 q11EdgeS002G005082P00AtanH4 q11EdgeS002G005082P00AtanH3 q11EdgeS002G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df9e9d189bbef21c : q11EdgeS002G005082P00AtanH2 = N3.frac (19065320286417193988237163597562786713794391628399064933025830240782933237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanH2_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 2 4 = q11EdgeS002G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH2 = N3.frac (19065320286417193988237163597562786713794391628399064933025830240782933237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df9e9d189bbef21c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH3 = N3.frac (9008914089189455103971163610730701038559000251295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54a72bd3f03153d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1472332541517571262929 : Int) * (9008914089189455103971163610730701038559000251295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13264117377249766106395930533825568080016488491449319576937381517743055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH3) = N3.frac (-13264117377249766106395930533825568080016488491449319576937381517743055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13264117377249766106395930533825568080016488491449319576937381517743055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19065320286417193988237163597562786713794391628399064933025830240782933237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH3)) = N3.frac (19065320286417193988237163597562786713794391628399064933025830240782933237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19065320286417193988237163597562786713794391628399064933025830240782933237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19065320286417193988237163597562786713794391628399064933025830240782933237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH3)) = q11EdgeS002G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 2 3 q11EdgeS002G005082P00AtanH3 q11EdgeS002G005082P00AtanH2 q11EdgeS002G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15f4ea43aa59bc43 : q11EdgeS002G005082P00AtanH1 = N3.frac (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanH1_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 1 5 = q11EdgeS002G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH1 = N3.frac (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15f4ea43aa59bc43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH2 = N3.frac (19065320286417193988237163597562786713794391628399064933025830240782933237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df9e9d189bbef21c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1472332541517571262929 : Int) * (19065320286417193988237163597562786713794391628399064933025830240782933237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28070491472147136909577978287304614302925293003621147975613644356835433681366348134223180071173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH2) = N3.frac (-28070491472147136909577978287304614302925293003621147975613644356835433681366348134223180071173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28070491472147136909577978287304614302925293003621147975613644356835433681366348134223180071173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH2)) = N3.frac (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH2)) = q11EdgeS002G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 1 4 q11EdgeS002G005082P00AtanH2 q11EdgeS002G005082P00AtanH1 q11EdgeS002G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9bea12410338166 : q11EdgeS002G005082P00AtanH0 = N3.frac (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanH0_exact : hsum (-q11EdgeS002G005082P00AtanDown ^ 2) 0 6 = q11EdgeS002G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge8 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (-1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P00AtanH0 = N3.frac (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f9bea12410338166
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P00AtanH1 = N3.frac (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15f4ea43aa59bc43
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1472332541517571262929 : Int) * (9608902268249146398896086360094854340252245501222683341433890484684819969743008008414687798099707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14147499497805221020906717864816757720638211628889663755427713391519910982099464302267434889980387601481198518254861803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH1) = N3.frac (-14147499497805221020906717864816757720638211628889663755427713391519910982099464302267434889980387601481198518254861803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14147499497805221020906717864816757720638211628889663755427713391519910982099464302267434889980387601481198518254861803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH1)) = N3.frac (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P00AtanDown ^ 2)) * q11EdgeS002G005082P00AtanH1)) = q11EdgeS002G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P00AtanDown ^ 2) 0 5 q11EdgeS002G005082P00AtanH1 q11EdgeS002G005082P00AtanH0 q11EdgeS002G005082P00AtanH1_exact hBridge33
theorem q11EdgeS002G005082P00AtanP0_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b92f877d1027028b : q11EdgeS002G005082P00AtanP1 = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP1_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP1 = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b92f877d1027028b
  have hBridge2 : q11EdgeS002G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP0 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472332541517571262929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1472332541517571262929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP0 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 0 q11EdgeS002G005082P00AtanP0 q11EdgeS002G005082P00AtanP1 q11EdgeS002G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8c6dc7b74bd85d6 : q11EdgeS002G005082P00AtanP2 = N3.frac (2167763112811590706661547357387920049659041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP2_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP2 = N3.frac (2167763112811590706661547357387920049659041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c8c6dc7b74bd85d6
  have hBridge2 : q11EdgeS002G005082P00AtanP1 = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b92f877d1027028b
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472332541517571262929 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2167763112811590706661547357387920049659041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP1 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (2167763112811590706661547357387920049659041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2167763112811590706661547357387920049659041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2167763112811590706661547357387920049659041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP1 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 1 q11EdgeS002G005082P00AtanP1 q11EdgeS002G005082P00AtanP2 q11EdgeS002G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c48f9929d229f04 : q11EdgeS002G005082P00AtanP3 = N3.frac (3191668173293930891419776949771048088543950317823691246212991089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP3_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP3 = N3.frac (3191668173293930891419776949771048088543950317823691246212991089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c48f9929d229f04
  have hBridge2 : q11EdgeS002G005082P00AtanP2 = N3.frac (2167763112811590706661547357387920049659041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c8c6dc7b74bd85d6
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2167763112811590706661547357387920049659041 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3191668173293930891419776949771048088543950317823691246212991089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP2 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (3191668173293930891419776949771048088543950317823691246212991089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3191668173293930891419776949771048088543950317823691246212991089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3191668173293930891419776949771048088543950317823691246212991089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP2 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 2 q11EdgeS002G005082P00AtanP2 q11EdgeS002G005082P00AtanP3 q11EdgeS002G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7953ac65d4e47b7a : q11EdgeS002G005082P00AtanP4 = N3.frac (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP4_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP4 = N3.frac (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7953ac65d4e47b7a
  have hBridge2 : q11EdgeS002G005082P00AtanP3 = N3.frac (3191668173293930891419776949771048088543950317823691246212991089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c48f9929d229f04
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3191668173293930891419776949771048088543950317823691246212991089 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP3 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP3 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 3 q11EdgeS002G005082P00AtanP3 q11EdgeS002G005082P00AtanP4 q11EdgeS002G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09c732ce46dfb4ac : q11EdgeS002G005082P00AtanP5 = N3.frac (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP5_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP5 = N3.frac (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09c732ce46dfb4ac
  have hBridge2 : q11EdgeS002G005082P00AtanP4 = N3.frac (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7953ac65d4e47b7a
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4699196913266597336544509535512617326219592118206796705254868614336746835460353039681 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP4 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP4 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 4 q11EdgeS002G005082P00AtanP4 q11EdgeS002G005082P00AtanP5 q11EdgeS002G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc6ec32cc6fae49c : q11EdgeS002G005082P00AtanP6 = N3.frac (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanP6_exact : (q11EdgeS002G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P00AtanP6 = N3.frac (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc6ec32cc6fae49c
  have hBridge2 : q11EdgeS002G005082P00AtanP5 = N3.frac (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09c732ce46dfb4ac
  have hBridge3 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38370985673 : Int) * (38370985673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1472332541517571262929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P00AtanDown ^ 2) = (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanDown) := pow_two q11EdgeS002G005082P00AtanDown
  have hBridge10 : (q11EdgeS002G005082P00AtanDown ^ 2) = N3.frac (1472332541517571262929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6918780534401335148089861142365871050589666512328746834321874785097890017475284790993159643276899221285649 : Int) * (1472332541517571262929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P00AtanP5 * (q11EdgeS002G005082P00AtanDown ^ 2)) = N3.frac (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P00AtanP5 * (q11EdgeS002G005082P00AtanDown ^ 2)) = q11EdgeS002G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P00AtanDown ^ 2) 5 q11EdgeS002G005082P00AtanP5 q11EdgeS002G005082P00AtanP6 q11EdgeS002G005082P00AtanP5_exact hBridge19
def q11EdgeS002G005082P00AtanSeries : QI := ⟨((1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Rat) / (45045 * 2 ^ 507)), ((1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G005082P00AtanShifted : QI := ⟨((1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Rat) / (45045 * 2 ^ 507)), ((1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G005082P00AtanPositive : QI := ⟨((540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G005082P00AtanValue : QI := ⟨((1650491109035 : Rat) / 1099511627776), ((1650491109037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d8e7b716e5e74441 : q11EdgeS002G005082P00AtanSeries.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ad307b4114857e3 : q11EdgeS002G005082P00AtanSeries.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanSeries_exact : atser q11EdgeS002G005082P00AtanRatio = q11EdgeS002G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P00AtanRatio q11EdgeS002G005082P00AtanDown q11EdgeS002G005082P00AtanUp q11EdgeS002G005082P00AtanH0 q11EdgeS002G005082P00AtanP6 q11EdgeS002G005082P00AtanSeries
    q11EdgeS002G005082P00AtanDown_exact q11EdgeS002G005082P00AtanUp_exact q11EdgeS002G005082P00AtanH0_exact q11EdgeS002G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00AtanDown = N3.frac (38370985673) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P00AtanUp = N3.frac (76741971347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P00AtanH0 = N3.frac (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f9bea12410338166
  have hBridge7 : q11EdgeS002G005082P00AtanP6 = N3.frac (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc6ec32cc6fae49c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38370985673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38370985673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38370985673 : Int) * (8723641394614634489094093214743031039693844768989527789328785831934011349065121960884960249793298504903796624612184654357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (334734718969147879337161125491831356400686811937183165491370203443625335356397196705114476145993158143075900526299896553562904027261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) = N3.frac (334734718969147879337161125491831356400686811937183165491370203443625335356397196705114476145993158143075900526299896553562904027261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38370985673 : Int) * (10186745728417417671498437115617372349027569791080445400865760162098888798982035866259437680522806037847360733015978991993405921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) = N3.frac (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat)) = N3.frac (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((334734718969147879337161125491831356400686811937183165491370203443625335356397196705114476145993158143075900526299896553562904027261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) - ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat))) = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((334734718969147879337161125491831356400686811937183165491370203443625335356397196705114476145993158143075900526299896553562904027261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (390875474399598682436723551005245638954443235935555373667078824976150619714959875208613027340376941627998974447418907981847960305164369833 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1315175694570562748815749671369226088813942793281340972175061940495244139642099521312397976621619841438639574275101231593547794375286644222157209881540929137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) + ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat))) = N3.frac (1315175694570562748815749671369226088813942793281340972175061940495244139642099521312397976621619841438639574275101231593547794375286644222157209881540929137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76741971347 : Int) * 549755813888 - (38370985673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082P00AtanUp - q11EdgeS002G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1315175694570562748815749671369226088813942793281340972175061940495244139642099521312397976621619841438639574275101231593547794375286644222157209881540929137 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) + ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P00AtanUp - q11EdgeS002G005082P00AtanDown)) = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P00AtanSeries.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8e7b716e5e74441
  have hBridge52 : q11EdgeS002G005082P00AtanSeries.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ad307b4114857e3
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) - ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat))) = q11EdgeS002G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanH0) + ((q11EdgeS002G005082P00AtanDown * q11EdgeS002G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P00AtanUp - q11EdgeS002G005082P00AtanDown)) = q11EdgeS002G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_27bcf8567073c9d3 : q11EdgeS002G005082P00AtanShifted.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9c15249bea3dbbd : q11EdgeS002G005082P00AtanShifted.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanShifted_exact : atanS q11EdgeS002G005082P00AtanReduced = q11EdgeS002G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P00AtanReduced q11EdgeS002G005082P00AtanRatio q11EdgeS002G005082P00AtanIndex q11EdgeS002G005082P00AtanSeries q11EdgeS002G005082P00AtanShifted
    q11EdgeS002G005082P00AtanIndex_exact q11EdgeS002G005082P00AtanRatio_exact q11EdgeS002G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00AtanSeries.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8e7b716e5e74441
  have hBridge5 : q11EdgeS002G005082P00AtanSeries.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ad307b4114857e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P00AtanSeries.lo) = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P00AtanSeries.hi) = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P00AtanShifted.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27bcf8567073c9d3
  have hBridge17 : q11EdgeS002G005082P00AtanShifted.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9c15249bea3dbbd
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P00AtanSeries.lo) = q11EdgeS002G005082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P00AtanSeries.hi) = q11EdgeS002G005082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9dd1e39358d4282e : q11EdgeS002G005082P00AtanPositive.lo = N3.frac (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fbb8d6d0fcebdea : q11EdgeS002G005082P00AtanPositive.hi = N3.frac (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P00AtanPositive_exact : atanP q11EdgeS002G005082P00AtanMagnitude = q11EdgeS002G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P00AtanMagnitude q11EdgeS002G005082P00AtanReduced q11EdgeS002G005082P00AtanShifted q11EdgeS002G005082P00AtanPositive
    q11EdgeS002G005082P00AtanReduced_exact q11EdgeS002G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00AtanMagnitude = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (1 : Int) * 10025901670000000000 < (143644934730098216613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133619033060098216612 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P00AtanShifted.lo = N3.frac (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27bcf8567073c9d3
  have hBridge24 : q11EdgeS002G005082P00AtanShifted.hi = N3.frac (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9c15249bea3dbbd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1315175694587728174041455710195225118015118718115623882738580449466246425438770037666784737163406851742899217322085411783045323834310747501511890156397110897 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P00AtanShifted.hi) = N3.frac (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1315175694570560040048712082150356802319734326929063017883436907096504626785842436588603351949684645750360105462895749560654873762254330015792295092457986447 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P00AtanShifted.lo) = N3.frac (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P00AtanPositive.lo = N3.frac (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9dd1e39358d4282e
  have hBridge46 : q11EdgeS002G005082P00AtanPositive.hi = N3.frac (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbb8d6d0fcebdea
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P00AtanShifted.hi) = q11EdgeS002G005082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P00AtanShifted.lo) = q11EdgeS002G005082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P00AtanValue_exact : atanI q11EdgeS002G005082P00AtanArgument = q11EdgeS002G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P00AtanArgument q11EdgeS002G005082P00AtanMagnitude q11EdgeS002G005082P00AtanPositive q11EdgeS002G005082P00AtanValue
    q11EdgeS002G005082P00AtanMagnitude_exact q11EdgeS002G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00AtanArgument = N3.frac (143644934730098216613) (10025901670000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10025901670000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10025901669999999999 rfl
  have hInt7 : (0 : Int) * 10025901670000000000 ≤ (143644934730098216613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143644934730098216613 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P00AtanPositive.lo = N3.frac (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9dd1e39358d4282e
  have hBridge10 : q11EdgeS002G005082P00AtanPositive.hi = N3.frac (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbb8d6d0fcebdea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650491109035 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184186222758582768428019372044439021952411695759943817923489613579311303616590576258445128759266705745907660247998379918039054378344220737757585220004945742201263275114496 rfl
  have hInt13 : (540378221852144391943434603375863741051760774301857797839313143323415823591568910172886483686303118861390058898070651036492310942728926365272158393406486847050870843069971 : Int) * 1099511627776 < ((1650491109035 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175798835670815938932195788828605909228249048781095863332064243051280363519758460178851993576720483606782014279652849082474108026708043739994327683470254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P00AtanPositive.lo) = N3.frac (1650491109035) 1099511627776 := root129_rdn_cert (1650491109035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650491109037 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184243031699725699327054204656163975794112547566015002153536512098074962765025896713770991794241825217460581555747721431085726005215982211768611313633087210190240871350271 rfl
  have hInt17 : (540378221852471848114224542325482740732043760643686417897269203210094673858139640597209588682097668570716954205551171055795860368072116010292264089311202294843988317743597 : Int) * 1099511627776 ≤ (1650491109037 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175742026729673008033160956216880955386548196975024679102017344532516704371323139723526130541745364135229092971903507569427436399836282265983301589842112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G005082P00AtanPositive.hi) = N3.frac (1650491109037) 1099511627776 := root129_rup_cert (1650491109037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P00AtanValue.lo = N3.frac (1650491109035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082P00AtanValue.hi = N3.frac (1650491109037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650491109035 : Int) * 1099511627776 = (1650491109035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P00AtanPositive.lo) = q11EdgeS002G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650491109037 : Int) * 1099511627776 = (1650491109037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P00AtanPositive.hi) = q11EdgeS002G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P00 : EV := ⟨⟨((-152694865823 : Rat) / 549755813888), ((-152694865821 : Rat) / 549755813888)⟩, ⟨((1683936767387 : Rat) / 2199023255552), ((1683936767389 : Rat) / 2199023255552)⟩, ⟨((1650491109035 : Rat) / 1099511627776), ((1650491109037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082P00AtU_exact : edge q11EdgeS002G005082P00U q11EdgeS002G005082Y = q11EdgeS002G005082P00 := by
  refine q11Edge082_exact q11EdgeS002G005082P00U q11EdgeS002G005082Y q11EdgeS002G005082P00LogArgument q11EdgeS002G005082P00AtanArgument q11EdgeS002G005082P00LogValue q11EdgeS002G005082P00AtanValue q11EdgeS002G005082P00
    q11EdgeS002G005082P00LogArgument_exact q11EdgeS002G005082P00AtanArgument_exact q11EdgeS002G005082P00LogValue_exact q11EdgeS002G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P00U = N3.frac (430934804190294649839) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (430934804190294649839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430934804190294649839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P00LogValue.lo = N3.frac (1683936767387) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P00LogValue.hi = N3.frac (1683936767389) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1683936767387 : Int) * (2199023255552 : Int) = (1683936767387 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) = N3.frac (1683936767387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1683936767389 : Int) * (2199023255552 : Int) = (1683936767389 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) = N3.frac (1683936767389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P00AtanValue.lo = N3.frac (1650491109035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082P00AtanValue.hi = N3.frac (1650491109037) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1683936767387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515086488165 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-515086488165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (430934804190294649839 : Int) * (-515086488165 : Int) * (88340287350146550619147599872000 : Int) = (-44393738983690159512431778531087 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-44393738983690159512431778531087) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1650491109035 : Int) * (345079247461509963356045312 : Int) = (77567163592472618383359375 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.lo) = N3.frac (77567163592472618383359375) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6795406719242042355319046144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-44393738983690159512431778531087 : Int) * 345079247461509963356045312 + (77567163592472618383359375 : Int) * 88340287350146550619147599872000) * (6795406719242042355319046144000 : Int) = (-1887426546462859169714752194699 : Int) * 88340287350146550619147599872000 * 345079247461509963356045312 := rfl
  have hBridge57 : ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.lo)) = N3.frac (-1887426546462859169714752194699) (6795406719242042355319046144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1683936767389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515086488163 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-515086488163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (430934804190294649839 : Int) * (-515086488163 : Int) * (33977033596210211776595230720000 : Int) = (-17074514993660686765675254104289 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-17074514993660686765675254104289) (33977033596210211776595230720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1650491109037 : Int) * (345079247461509963356045312 : Int) = (77567163592566611211515625 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.hi) = N3.frac (77567163592566611211515625) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-17074514993660686765675254104289 : Int) * 345079247461509963356045312 + (77567163592566611211515625 : Int) * 33977033596210211776595230720000) * (441701436750732753095737999360000 : Int) = (-122682725519103665603038303355757 : Int) * 33977033596210211776595230720000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.hi)) = N3.frac (-122682725519103665603038303355757) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6795406719242042355319046144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-305389731646 : Int) * 6795406719242042355319046144000 ≤ (-1887426546462859169714752194699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5740198591734255434885104664576 rfl
  have hInt80 : (-1887426546462859169714752194699 : Int) * 1099511627776 < ((-305389731646 : Int)+1) * 6795406719242042355319046144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055208127507786920433941479423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.lo))) = N3.frac (-305389731646) 1099511627776 := root129_rdn_cert (-305389731646 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-305389731642 : Int)-1) * 441701436750732753095737999360000 < (-122682725519103665603038303355757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127927399832979537622443457773567 rfl
  have hInt84 : (-122682725519103665603038303355757 : Int) * 1099511627776 ≤ (-305389731642 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313774036917753215473294541586432 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.hi))) = N3.frac (-305389731642) 1099511627776 := root129_rup_cert (-305389731642 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P00.g.lo = N3.frac (-152694865823) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-305389731646 : Int) * 549755813888 = (-152694865823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.lo))) = q11EdgeS002G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P00.g.hi = N3.frac (-152694865821) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-305389731642 : Int) * 549755813888 = (-152694865821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P00AtanValue.hi))) = q11EdgeS002G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P00.l.lo = N3.frac (1683936767387) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1683936767387 : Int) * 2199023255552 = (1683936767387 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.lo) = q11EdgeS002G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P00.l.hi = N3.frac (1683936767389) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1683936767389 : Int) * 2199023255552 = (1683936767389 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P00LogValue.hi) = q11EdgeS002G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P00.a.lo = N3.frac (1650491109035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1650491109035 : Int) * 1099511627776 = (1650491109035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082P00AtanValue.lo = q11EdgeS002G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P00.a.hi = N3.frac (1650491109037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1650491109037 : Int) * 1099511627776 = (1650491109037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082P00AtanValue.hi = q11EdgeS002G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P00_exact : edge (q11EdgeS002G005082X - pinnedEdge 0) q11EdgeS002G005082Y = q11EdgeS002G005082P00 := by
  rw [q11EdgeS002G005082P00U_exact]
  exact q11EdgeS002G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
