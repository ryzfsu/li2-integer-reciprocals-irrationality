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
def q11EdgeS002G005082P08U : Rat := ((230072245945153844839 : Rat) / 200862558245140805000)
def q11EdgeS002G005082P08LogArgument : Rat := ((53837906692915938898396577523944486935921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082P08AtanArgument : Rat := ((230072245945153844839 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082P08U_exact : q11EdgeS002G005082X - pinnedEdge 8 = q11EdgeS002G005082P08U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (40 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (230072245945153844839 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 8) = N3.frac (230072245945153844839) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P08U = N3.frac (230072245945153844839) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230072245945153844839 : Int) * 200862558245140805000 = (230072245945153844839 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 8) = q11EdgeS002G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P08LogArgument_exact : q11EdgeS002G005082P08U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P08LogArgument := by
  have hBridge1 : q11EdgeS002G005082P08U = N3.frac (230072245945153844839) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230072245945153844839 : Int) * (230072245945153844839 : Int) * (40345767304782582385052394276048025000000 : Int) = (52933238354247359798296577523944486935921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082P08U * q11EdgeS002G005082P08U) = N3.frac (52933238354247359798296577523944486935921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08U ^ 2) = (q11EdgeS002G005082P08U * q11EdgeS002G005082P08U) := pow_two q11EdgeS002G005082P08U
  have hBridge8 : (q11EdgeS002G005082P08U ^ 2) = N3.frac (52933238354247359798296577523944486935921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52933238354247359798296577523944486935921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P08U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P08LogArgument = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 = (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P08U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P08AtanArgument_exact : q11EdgeS002G005082P08U / q11EdgeS002G005082Y = q11EdgeS002G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P08U = N3.frac (230072245945153844839) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230072245945153844839 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (230072245945153844839 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P08U / q11EdgeS002G005082Y) = N3.frac (230072245945153844839) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P08AtanArgument = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230072245945153844839 : Int) * 30077705010000000000 = (230072245945153844839 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P08U / q11EdgeS002G005082Y) = q11EdgeS002G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P08LogK : Int := 1
def q11EdgeS002G005082P08LogDown : Rat := ((91700146599 : Rat) / 137438953472)
def q11EdgeS002G005082P08LogUp : Rat := ((733601172793 : Rat) / 1099511627776)
def q11EdgeS002G005082P08LogY : Rat := ((-45738806873 : Rat) / 229139100071)
theorem q11EdgeS002G005082P08LogK_exact : logRed q11EdgeS002G005082P08LogArgument = q11EdgeS002G005082P08LogK := by
  have hBridge1 : q11EdgeS002G005082P08LogArgument = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19338064396059746823263394688784952617519 : Int) * 53837906692915938898396577523944486935921 + (25804959878734295896388335340861411619879 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P08LogArgument.num = (53837906692915938898396577523944486935921 : Int) ∧ q11EdgeS002G005082P08LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-19338064396059746823263394688784952617519) (25804959878734295896388335340861411619879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53837906692915938898396577523944486935921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53837906692915938898396577523944486935921 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53837906692915938898396577523944486935921 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53837906692915938898396577523944486935921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P08LogArgument / pow2z (1 : Int)) = N3.frac (53837906692915938898396577523944486935921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80691534609565164770104788552096050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80691534609565164770104788552096049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53837906692915938898396577523944486935921 : Int) * 3 ≤ (4 : Int) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161252418359512842385229421636550739192237 rfl
  have hBridge42 : (q11EdgeS002G005082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80691534609565164770104788552096050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80691534609565164770104788552096049999999 rfl
  have hInt45 : (2 : Int) * 80691534609565164770104788552096050000000 ≤ (53837906692915938898396577523944486935921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130650859617487154980155467641360807763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53837906692915938898396577523944486935921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G005082P08LogDown_exact : rdn (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK) = q11EdgeS002G005082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogArgument = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53837906692915938898396577523944486935921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK) = N3.frac (53837906692915938898396577523944486935921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80691534609565164770104788552096050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733601172792 : Int) * 80691534609565164770104788552096050000000 ≤ (53837906692915938898396577523944486935921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17146249613783287186740577344993715741696 rfl
  have hInt18 : (53837906692915938898396577523944486935921 : Int) * 1099511627776 < ((733601172792 : Int)+1) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63545284995781877583364211207102334258303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK)) = N3.frac (733601172792) 1099511627776 := root129_rdn_cert (733601172792 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P08LogDown = N3.frac (91700146599) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733601172792 : Int) * 137438953472 = (91700146599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK)) = q11EdgeS002G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P08LogUp_exact : rup (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK) = q11EdgeS002G005082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogArgument = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80691534609565164770104788552096050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53837906692915938898396577523944486935921 : Int) * 1 * (80691534609565164770104788552096050000000 : Int) = (53837906692915938898396577523944486935921 : Int) * 40345767304782582385052394276048025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK) = N3.frac (53837906692915938898396577523944486935921) (80691534609565164770104788552096050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80691534609565164770104788552096050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733601172793 : Int)-1) * 80691534609565164770104788552096050000000 < (53837906692915938898396577523944486935921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17146249613783287186740577344993715741695 rfl
  have hInt18 : (53837906692915938898396577523944486935921 : Int) * 1099511627776 ≤ (733601172793 : Int) * 80691534609565164770104788552096050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63545284995781877583364211207102334258304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK)) = N3.frac (733601172793) 1099511627776 := root129_rup_cert (733601172793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P08LogUp = N3.frac (733601172793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733601172793 : Int) * 1099511627776 = (733601172793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P08LogArgument / pow2z q11EdgeS002G005082P08LogK)) = q11EdgeS002G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P08LogY_exact : logCoordinate q11EdgeS002G005082P08LogDown = q11EdgeS002G005082P08LogY := by
  have hBridge1 : q11EdgeS002G005082P08LogDown = N3.frac (91700146599) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91700146599 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45738806873 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P08LogDown - (1 : Rat)) = N3.frac (-45738806873) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91700146599 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229139100071 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P08LogDown + (1 : Rat)) = N3.frac (229139100071) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45738806873 : Int) * 137438953472 * (229139100071 : Int) = (-45738806873 : Int) * 137438953472 * (229139100071 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P08LogDown - (1 : Rat)) / (q11EdgeS002G005082P08LogDown + (1 : Rat))) = N3.frac (-45738806873) (229139100071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P08LogDown = ((q11EdgeS002G005082P08LogDown - (1 : Rat)) / (q11EdgeS002G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P08LogDown = N3.frac (-45738806873) (229139100071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt23 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45738806873 : Int) * 229139100071 = (-45738806873 : Int) * 229139100071 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P08LogDown = q11EdgeS002G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P08LogH0 : Rat := ((200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044 : Rat) / 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495)
def q11EdgeS002G005082P08LogH1 : Rat := ((1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981 : Rat) / 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695)
def q11EdgeS002G005082P08LogH2 : Rat := ((14750354891355795393399780814685268320786876316894218134767984673331104 : Rat) / 71647397118202064534272347033658990963106120565510332212772380217540895)
def q11EdgeS002G005082P08LogH3 : Rat := ((40235920795561891320057051336229302525911527865 : Rat) / 272917891262387990130500210056060334892875356419)
def q11EdgeS002G005082P08LogH4 : Rat := ((596380345082315602598612 : Rat) / 5197967990953427468299059)
def q11EdgeS002G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P08LogP1 : Rat := ((2092038454165592038129 : Rat) / 52504727181347752205041)
def q11EdgeS002G005082P08LogP2 : Rat := ((4376624893707559938911625148223716189820641 : Rat) / 2756746376387757476065658687434952877705811681)
def q11EdgeS002G005082P08LogP3 : Rat := ((9156067577094612258988163555297270806193161222855868186143220689 : Rat) / 144742216400408211180348175825573719117386102152546125682368444883921)
def q11EdgeS002G005082P08LogP4 : Rat := ((19154845460220710333360996968754084730216148497304916467521040823747601075787749650881 : Rat) / 7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761)
def q11EdgeS002G005082P08LogP5 : Rat := ((40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649 : Rat) / 399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201)
def q11EdgeS002G005082P08LogP6 : Rat := ((83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721 : Rat) / 20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241)
theorem q11EdgeS002G005082P08LogH6_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 6 0 = q11EdgeS002G005082P08LogH6 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P08LogH5_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 5 1 = q11EdgeS002G005082P08LogH5 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52504727181347752205041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH6)) = q11EdgeS002G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 5 0 q11EdgeS002G005082P08LogH6 q11EdgeS002G005082P08LogH5 q11EdgeS002G005082P08LogH6_exact hBridge32
theorem q11EdgeS002G005082P08LogH4_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 4 2 = q11EdgeS002G005082P08LogH4 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH4 = N3.frac (596380345082315602598612) (5197967990953427468299059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (577551998994825274255451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (1 : Int) * (577551998994825274255451 : Int) = (2092038454165592038129 : Int) * 52504727181347752205041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH5) = N3.frac (2092038454165592038129) (577551998994825274255451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (577551998994825274255451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5197967990953427468299059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 577551998994825274255451 + (2092038454165592038129 : Int) * 9) * (5197967990953427468299059 : Int) = (596380345082315602598612 : Int) * 9 * 577551998994825274255451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH5)) = N3.frac (596380345082315602598612) (5197967990953427468299059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5197967990953427468299059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5197967990953427468299059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (596380345082315602598612 : Int) * 5197967990953427468299059 = (596380345082315602598612 : Int) * 5197967990953427468299059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH5)) = q11EdgeS002G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 4 1 q11EdgeS002G005082P08LogH5 q11EdgeS002G005082P08LogH4 q11EdgeS002G005082P08LogH5_exact hBridge32
theorem q11EdgeS002G005082P08LogH3_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 3 3 = q11EdgeS002G005082P08LogH3 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH3 = N3.frac (40235920795561891320057051336229302525911527865) (272917891262387990130500210056060334892875356419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH4 = N3.frac (596380345082315602598612) (5197967990953427468299059) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5197967990953427468299059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (596380345082315602598612 : Int) * (272917891262387990130500210056060334892875356419 : Int) = (1247650615220749872842735613934968969786476948 : Int) * 52504727181347752205041 * 5197967990953427468299059 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH4) = N3.frac (1247650615220749872842735613934968969786476948) (272917891262387990130500210056060334892875356419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272917891262387990130500210056060334892875356419 + (1247650615220749872842735613934968969786476948 : Int) * 7) * (272917891262387990130500210056060334892875356419 : Int) = (40235920795561891320057051336229302525911527865 : Int) * 7 * 272917891262387990130500210056060334892875356419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH4)) = N3.frac (40235920795561891320057051336229302525911527865) (272917891262387990130500210056060334892875356419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40235920795561891320057051336229302525911527865 : Int) * 272917891262387990130500210056060334892875356419 = (40235920795561891320057051336229302525911527865 : Int) * 272917891262387990130500210056060334892875356419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH4)) = q11EdgeS002G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 3 2 q11EdgeS002G005082P08LogH4 q11EdgeS002G005082P08LogH3 q11EdgeS002G005082P08LogH4_exact hBridge32
theorem q11EdgeS002G005082P08LogH2_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 2 4 = q11EdgeS002G005082P08LogH2 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH2 = N3.frac (14750354891355795393399780814685268320786876316894218134767984673331104) (71647397118202064534272347033658990963106120565510332212772380217540895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH3 = N3.frac (40235920795561891320057051336229302525911527865) (272917891262387990130500210056060334892875356419) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272917891262387990130500210056060334892875356419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14329479423640412906854469406731798192621224113102066442554476043508179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (40235920795561891320057051336229302525911527865 : Int) * (14329479423640412906854469406731798192621224113102066442554476043508179 : Int) = (84175093543076497309062281590694025633130440758430338442701725964585 : Int) * 52504727181347752205041 * 272917891262387990130500210056060334892875356419 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH3) = N3.frac (84175093543076497309062281590694025633130440758430338442701725964585) (14329479423640412906854469406731798192621224113102066442554476043508179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14329479423640412906854469406731798192621224113102066442554476043508179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71647397118202064534272347033658990963106120565510332212772380217540895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14329479423640412906854469406731798192621224113102066442554476043508179 + (84175093543076497309062281590694025633130440758430338442701725964585 : Int) * 5) * (71647397118202064534272347033658990963106120565510332212772380217540895 : Int) = (14750354891355795393399780814685268320786876316894218134767984673331104 : Int) * 5 * 14329479423640412906854469406731798192621224113102066442554476043508179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH3)) = N3.frac (14750354891355795393399780814685268320786876316894218134767984673331104) (71647397118202064534272347033658990963106120565510332212772380217540895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71647397118202064534272347033658990963106120565510332212772380217540895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71647397118202064534272347033658990963106120565510332212772380217540895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14750354891355795393399780814685268320786876316894218134767984673331104 : Int) * 71647397118202064534272347033658990963106120565510332212772380217540895 = (14750354891355795393399780814685268320786876316894218134767984673331104 : Int) * 71647397118202064534272347033658990963106120565510332212772380217540895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH3)) = q11EdgeS002G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 2 3 q11EdgeS002G005082P08LogH3 q11EdgeS002G005082P08LogH2 q11EdgeS002G005082P08LogH3_exact hBridge32
theorem q11EdgeS002G005082P08LogH1_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 1 5 = q11EdgeS002G005082P08LogH1 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH1 = N3.frac (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981) (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH2 = N3.frac (14750354891355795393399780814685268320786876316894218134767984673331104) (71647397118202064534272347033658990963106120565510332212772380217540895) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71647397118202064534272347033658990963106120565510332212772380217540895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (14750354891355795393399780814685268320786876316894218134767984673331104 : Int) * (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) = (30858309645305857488334069782782008293999758428394930414548732760923441220867947783009664416 : Int) * 52504727181347752205041 * 71647397118202064534272347033658990963106120565510332212772380217540895 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH2) = N3.frac (30858309645305857488334069782782008293999758428394930414548732760923441220867947783009664416) (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 + (30858309645305857488334069782782008293999758428394930414548732760923441220867947783009664416 : Int) * 3) * (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) = (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981 : Int) * 3 * 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH2)) = N3.frac (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981) (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981 : Int) * 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 = (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981 : Int) * 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH2)) = q11EdgeS002G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 1 4 q11EdgeS002G005082P08LogH2 q11EdgeS002G005082P08LogH1 q11EdgeS002G005082P08LogH2_exact hBridge32
theorem q11EdgeS002G005082P08LogH0_exact : hsum (q11EdgeS002G005082P08LogY ^ 2) 0 6 = q11EdgeS002G005082P08LogH0 := by
  have hBridge1 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt2 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge6 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge8 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P08LogH0 = N3.frac (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044) (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P08LogH1 = N3.frac (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981) (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695) := rfl
  have hInt19 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2092038454165592038129 : Int) * (1284800655960266040133743523854119253661671953827491155939025160392405498117547577283957214981 : Int) * (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) = (2687852378206053611240035340103094466823556169826480585613442957797095370781723695698885547172573496777138402010549 : Int) * 52504727181347752205041 * 3761827038944880547936228362214011736103016586197288676573429282894446170690038888502842651695 := rfl
  have hBridge23 : ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH1) = N3.frac (2687852378206053611240035340103094466823556169826480585613442957797095370781723695698885547172573496777138402010549) (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 + (2687852378206053611240035340103094466823556169826480585613442957797095370781723695698885547172573496777138402010549 : Int) * 1) * (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) = (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044 : Int) * 1 * 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH1)) = N3.frac (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044) (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044 : Int) * 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 = (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044 : Int) * 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P08LogY ^ 2) * q11EdgeS002G005082P08LogH1)) = q11EdgeS002G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 0 5 q11EdgeS002G005082P08LogH1 q11EdgeS002G005082P08LogH0 q11EdgeS002G005082P08LogH1_exact hBridge32
theorem q11EdgeS002G005082P08LogP0_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P08LogP0 := by
  have hBridge1 : q11EdgeS002G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P08LogP1_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P08LogP1 := by
  have hBridge1 : q11EdgeS002G005082P08LogP1 = N3.frac (2092038454165592038129) (52504727181347752205041) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2092038454165592038129 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 1 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP0 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2092038454165592038129 : Int) * 52504727181347752205041 = (2092038454165592038129 : Int) * 52504727181347752205041 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP0 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 0 q11EdgeS002G005082P08LogP0 q11EdgeS002G005082P08LogP1 q11EdgeS002G005082P08LogP0_exact hBridge19
theorem q11EdgeS002G005082P08LogP2_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P08LogP2 := by
  have hBridge1 : q11EdgeS002G005082P08LogP2 = N3.frac (4376624893707559938911625148223716189820641) (2756746376387757476065658687434952877705811681) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP1 = N3.frac (2092038454165592038129) (52504727181347752205041) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2756746376387757476065658687434952877705811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092038454165592038129 : Int) * (2092038454165592038129 : Int) * (2756746376387757476065658687434952877705811681 : Int) = (4376624893707559938911625148223716189820641 : Int) * 52504727181347752205041 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP1 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (4376624893707559938911625148223716189820641) (2756746376387757476065658687434952877705811681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2756746376387757476065658687434952877705811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2756746376387757476065658687434952877705811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4376624893707559938911625148223716189820641 : Int) * 2756746376387757476065658687434952877705811681 = (4376624893707559938911625148223716189820641 : Int) * 2756746376387757476065658687434952877705811681 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP1 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 1 q11EdgeS002G005082P08LogP1 q11EdgeS002G005082P08LogP2 q11EdgeS002G005082P08LogP1_exact hBridge19
theorem q11EdgeS002G005082P08LogP3_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P08LogP3 := by
  have hBridge1 : q11EdgeS002G005082P08LogP3 = N3.frac (9156067577094612258988163555297270806193161222855868186143220689) (144742216400408211180348175825573719117386102152546125682368444883921) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP2 = N3.frac (4376624893707559938911625148223716189820641) (2756746376387757476065658687434952877705811681) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (2756746376387757476065658687434952877705811681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144742216400408211180348175825573719117386102152546125682368444883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4376624893707559938911625148223716189820641 : Int) * (2092038454165592038129 : Int) * (144742216400408211180348175825573719117386102152546125682368444883921 : Int) = (9156067577094612258988163555297270806193161222855868186143220689 : Int) * 2756746376387757476065658687434952877705811681 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP2 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (9156067577094612258988163555297270806193161222855868186143220689) (144742216400408211180348175825573719117386102152546125682368444883921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144742216400408211180348175825573719117386102152546125682368444883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144742216400408211180348175825573719117386102152546125682368444883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9156067577094612258988163555297270806193161222855868186143220689 : Int) * 144742216400408211180348175825573719117386102152546125682368444883921 = (9156067577094612258988163555297270806193161222855868186143220689 : Int) * 144742216400408211180348175825573719117386102152546125682368444883921 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP2 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 2 q11EdgeS002G005082P08LogP2 q11EdgeS002G005082P08LogP3 q11EdgeS002G005082P08LogP2_exact hBridge19
theorem q11EdgeS002G005082P08LogP4_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P08LogP4 := by
  have hBridge1 : q11EdgeS002G005082P08LogP4 = N3.frac (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881) (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP3 = N3.frac (9156067577094612258988163555297270806193161222855868186143220689) (144742216400408211180348175825573719117386102152546125682368444883921) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (144742216400408211180348175825573719117386102152546125682368444883921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9156067577094612258988163555297270806193161222855868186143220689 : Int) * (2092038454165592038129 : Int) * (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 : Int) = (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881 : Int) * 144742216400408211180348175825573719117386102152546125682368444883921 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP3 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881) (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881 : Int) * 7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 = (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881 : Int) * 7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP3 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 3 q11EdgeS002G005082P08LogP3 q11EdgeS002G005082P08LogP4 q11EdgeS002G005082P08LogP3_exact hBridge19
theorem q11EdgeS002G005082P08LogP5_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P08LogP5 := by
  have hBridge1 : q11EdgeS002G005082P08LogP5 = N3.frac (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649) (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP4 = N3.frac (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881) (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19154845460220710333360996968754084730216148497304916467521040823747601075787749650881 : Int) * (2092038454165592038129 : Int) * (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 : Int) = (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649 : Int) * 7599650583727031409972178509523256032531346638782401366815008652312012466040482603036045761 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP4 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649) (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649 : Int) * 399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 = (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649 : Int) * 399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP4 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 4 q11EdgeS002G005082P08LogP4 q11EdgeS002G005082P08LogP5 q11EdgeS002G005082P08LogP4_exact hBridge19
theorem q11EdgeS002G005082P08LogP6_exact : (q11EdgeS002G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P08LogP6 := by
  have hBridge1 : q11EdgeS002G005082P08LogP6 = N3.frac (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721) (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241) := rfl
  have hBridge2 : q11EdgeS002G005082P08LogP5 = N3.frac (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649) (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201) := rfl
  have hBridge3 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hInt4 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge8 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge10 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge9.trans hBridge8
  have hInt11 : (399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40072673286380943244390335140688360235957778208406649753689101238812722022995518937782253436873792990441649 : Int) * (2092038454165592038129 : Int) * (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 : Int) = (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721 : Int) * 399017580572157977603639193407604660716020001202794118811253239988491710960501562411782162945914114135593130881201 * 52504727181347752205041 := rfl
  have hBridge15 : (q11EdgeS002G005082P08LogP5 * (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721) (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721 : Int) * 20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 = (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721 : Int) * 20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 := rfl
  have hBridge19 : (q11EdgeS002G005082P08LogP5 * (q11EdgeS002G005082P08LogY ^ 2)) = q11EdgeS002G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08LogY ^ 2) 5 q11EdgeS002G005082P08LogP5 q11EdgeS002G005082P08LogP6 q11EdgeS002G005082P08LogP5_exact hBridge19
def q11EdgeS002G005082P08LogPositive : QI := ⟨((39649944171 : Rat) / 137438953472), ((317199557029 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P08LogPositive_exact : logPos q11EdgeS002G005082P08LogArgument q11EdgeS002G005082P08LogK = q11EdgeS002G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P08LogArgument q11EdgeS002G005082P08LogK q11EdgeS002G005082P08LogDown q11EdgeS002G005082P08LogUp q11EdgeS002G005082P08LogY q11EdgeS002G005082P08LogH0 q11EdgeS002G005082P08LogP6 q11EdgeS002G005082P08LogPositive
    q11EdgeS002G005082P08LogDown_exact q11EdgeS002G005082P08LogUp_exact q11EdgeS002G005082P08LogY_exact q11EdgeS002G005082P08LogH0_exact q11EdgeS002G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08LogDown = N3.frac (91700146599) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G005082P08LogUp = N3.frac (733601172793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P08LogY = N3.frac (-45738806873) (229139100071) := rfl
  have hBridge7 : q11EdgeS002G005082P08LogH0 = N3.frac (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044) (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495) := rfl
  have hBridge8 : q11EdgeS002G005082P08LogP6 = N3.frac (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721) (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91700146599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91700146598 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229139100071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229139100070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45738806873 : Int) * 1 < (0 : Int) * 229139100071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45738806872 rfl
  have hBridge16 : q11EdgeS002G005082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P08LogY) = N3.frac (45738806873) (229139100071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45738806873) (229139100071))
  have hInt18 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45738806873 : Int) * (200201554761424252525041436076867401521253456765209569397183796752100492296229997089531056205400059993895738188205044 : Int) * (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) = (-9156980248907117476661252841042412861009958263867575800029280709729209074225488142867413069914501563763410727888081434040467412 : Int) * 229139100071 * 197513702383218198913801400736764307054429900595383088811570353794303396925448273393832170658227486497118599786194495 := rfl
  have hBridge22 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0) = N3.frac (-9156980248907117476661252841042412861009958263867575800029280709729209074225488142867413069914501563763410727888081434040467412) (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9156980248907117476661252841042412861009958263867575800029280709729209074225488142867413069914501563763410727888081434040467412 : Int) * (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) = (-18313960497814234953322505682084825722019916527735151600058561419458418148450976285734826139829003127526821455776162868080934824 : Int) * 1 * 45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) = N3.frac (-18313960497814234953322505682084825722019916527735151600058561419458418148450976285734826139829003127526821455776162868080934824) (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4800534998245470006347143391328761294020816690120521491926378116637085779766549128904232177052887031505415931157099517050384665082614240782590831111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45738806873 : Int) * (83833573476323203402825453790411618985804141059889145199947827406645285887268515287447859655455016970657930574604712473757634721 : Int) * (4800534998245470006347143391328761294020816690120521491926378116637085779766549128904232177052887031505415931157099517050384665082614240782590831111 : Int) = (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 229139100071 * 20950309208502599742005876821748641064212363470753981688427882525325036715551695551305132091861330750549606976147141285550731559164334241 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) = N3.frac (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433) (4800534998245470006347143391328761294020816690120521491926378116637085779766549128904232177052887031505415931157099517050384665082614240782590831111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229139100071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45738806873 : Int) * (-45738806873 : Int) * (52504727181347752205041 : Int) = (2092038454165592038129 : Int) * 229139100071 * 229139100071 := rfl
  have hBridge37 : (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) = N3.frac (2092038454165592038129) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P08LogY ^ 2) = (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogY) := pow_two q11EdgeS002G005082P08LogY
  have hBridge39 : (q11EdgeS002G005082P08LogY ^ 2) = N3.frac (2092038454165592038129) (52504727181347752205041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52504727181347752205041 - (2092038454165592038129 : Int) * 1) * (52504727181347752205041 : Int) = (50412688727182160166912 : Int) * 1 * 52504727181347752205041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2)) = N3.frac (50412688727182160166912) (52504727181347752205041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4800534998245470006347143391328761294020816690120521491926378116637085779766549128904232177052887031505415931157099517050384665082614240782590831111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52504727181347752205041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4609258815013248452666310458838321272482093772986990393224652530942279407590150117205108379804456301568042690992681174716101496050614354454513713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50412688727182160166912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 52504727181347752205041 * (4609258815013248452666310458838321272482093772986990393224652530942279407590150117205108379804456301568042690992681174716101496050614354454513713152 : Int) = (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 4800534998245470006347143391328761294020816690120521491926378116637085779766549128904232177052887031505415931157099517050384665082614240782590831111 * (50412688727182160166912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))) = N3.frac (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433) (4609258815013248452666310458838321272482093772986990393224652530942279407590150117205108379804456301568042690992681174716101496050614354454513713152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4609258815013248452666310458838321272482093772986990393224652530942279407590150117205108379804456301568042690992681174716101496050614354454513713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * (2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 : Int) = (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 1 * 4609258815013248452666310458838321272482093772986990393224652530942279407590150117205108379804456301568042690992681174716101496050614354454513713152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2)))) = N3.frac (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433) (2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G005082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G005082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G005082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733601172793 : Int) * 137438953472 - (91700146599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733601172792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91700146599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (733601172792 : Int) = (1 : Int) * 1099511627776 * (91700146599 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) / q11EdgeS002G005082P08LogDown) = N3.frac (1) (733601172792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18313960497814234953322505682084825722019916527735151600058561419458418148450976285734826139829003127526821455776162868080934824 : Int) * 2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 - (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145) * (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) = (-153875998955720369185420780871620417768664725539364436332481457033656461234835035023347386668147799651434395998809923171311788885235439755772014733693 : Int) * 45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 * 2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) = N3.frac (-153875998955720369185420780871620417768664725539364436332481457033656461234835035023347386668147799651434395998809923171311788885235439755772014733693) (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-153875998955720369185420780871620417768664725539364436332481457033656461234835035023347386668147799651434395998809923171311788885235439755772014733693 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) * (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Int) = (10462076005203629922278634130303612706758144860272210278015225195446712640096424731396663479251784144974184140056457447107383512646966454684601268521070350614663443 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogK : Rat) * L2.lo)) = N3.frac (10462076005203629922278634130303612706758144860272210278015225195446712640096424731396663479251784144974184140056457447107383512646966454684601268521070350614663443) (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18313960497814234953322505682084825722019916527735151600058561419458418148450976285734826139829003127526821455776162868080934824 : Int) * 2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 + (3834447626707002238570529853448222859966955736541919139089468647428485168013647070226025733838065342159860594297686862152894535113098237433 : Int) * 45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145) * (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) = (-153875997690352652372110042143345566130751181750269043273648141134131807583434929578843853493559307484872833086055927053075124374780243168449596380803 : Int) * 45258112015781946071937922666441409682885984236380068067775499760729760617835525643723476546634737967946060089564219594074309145 * 2304629407506624226333155229419160636241046886493495196612326265471139703795075058602554189902228150784021345496340587358050748025307177227256856576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) = N3.frac (-153875997690352652372110042143345566130751181750269043273648141134131807583434929578843853493559307484872833086055927053075124374780243168449596380803) (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733601172792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-153875997690352652372110042143345566130751181750269043273648141134131807583434929578843853493559307484872833086055927053075124374780243168449596380803 : Int) * 733601172792 + (1 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) * (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) = (-153875997689834300076146073892022342020899067160167355185136077332058875095588555853650487261701276339712248503576306188070513297318079026658746455683 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 * 733601172792 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) / q11EdgeS002G005082P08LogDown)) = N3.frac (-153875997689834300076146073892022342020899067160167355185136077332058875095588555853650487261701276339712248503576306188070513297318079026658746455683) (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-153875997689834300076146073892022342020899067160167355185136077332058875095588555853650487261701276339712248503576306188070513297318079026658746455683 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040) * (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Int) = (10462076125927933082913149018288524505722705272874753408157928484275468290300846061228705930878820306052786829472149264211784062528353872099013447651069099798556397 : Int) * 380263852238592997344970612854161504979772736271426707441033833802738051126187384669421441333867644879363522006896196914078373424175684242497381335040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) / q11EdgeS002G005082P08LogDown)) + ((q11EdgeS002G005082P08LogK : Rat) * L2.hi)) = N3.frac (10462076125927933082913149018288524505722705272874753408157928484275468290300846061228705930878820306052786829472149264211784062528353872099013447651069099798556397) (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317199553368 : Int) * 36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 ≤ (10462076005203629922278634130303612706758144860272210278015225195446712640096424731396663479251784144974184140056457447107383512646966454684601268521070350614663443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21815728795204381266355876848208129484444592395240291063548562449539621874313186582521578983841160620952168067095496946234161725989544204697457358139644347330592768 rfl
  have hInt115 : (10462076005203629922278634130303612706758144860272210278015225195446712640096424731396663479251784144974184140056457447107383512646966454684601268521070350614663443 : Int) * 1099511627776 < ((317199553368 : Int)+1) * 36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14449058138560362285372430194310629764267254554473101903774152718720766607417025120723721436335120819721995942656413922799496628214222069039246641860355652669407231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogK : Rat) * L2.lo))) = N3.frac (317199553368) 1099511627776 := root129_rdn_cert (317199553368 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317199557029 : Int)-1) * 36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 < (10462076125927933082913149018288524505722705272874753408157928484275468290300846061228705930878820306052786829472149264211784062528353872099013447651069099798556397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30470631488800051437148777836861569795997137984671934931504848089338342257501937375898310256599666676530568516724443815838348386810086565785037586165737760407683071 rfl
  have hInt119 : (10462076125927933082913149018288524505722705272874753408157928484275468290300846061228705930878820306052786829472149264211784062528353872099013447651069099798556397 : Int) * 1099511627776 ≤ (317199557029 : Int) * 36264786933764743551728307042518759248711846949713392967322715168260388481730211703245300420176281440674164009751910869033658354203766273736704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5794155444964692114579529205657189452714708965041458035817867078922046224228274327346990163576614764143595493027467053195309967393679707951666413834262239592316928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) / q11EdgeS002G005082P08LogDown)) + ((q11EdgeS002G005082P08LogK : Rat) * L2.hi))) = N3.frac (317199557029) 1099511627776 := root129_rup_cert (317199557029 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P08LogPositive.lo = N3.frac (39649944171) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G005082P08LogPositive.hi = N3.frac (317199557029) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317199553368 : Int) * 137438953472 = (39649944171 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogK : Rat) * L2.lo))) = q11EdgeS002G005082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317199557029 : Int) * 1099511627776 = (317199557029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P08LogY * q11EdgeS002G005082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P08LogY) * q11EdgeS002G005082P08LogP6) / ((1 : Rat) - (q11EdgeS002G005082P08LogY ^ 2))))) + ((q11EdgeS002G005082P08LogUp - q11EdgeS002G005082P08LogDown) / q11EdgeS002G005082P08LogDown)) + ((q11EdgeS002G005082P08LogK : Rat) * L2.hi))) = q11EdgeS002G005082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P08LogValue : QI := ⟨((39649944171 : Rat) / 137438953472), ((317199557029 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P08LogValue_exact : logI q11EdgeS002G005082P08LogArgument = q11EdgeS002G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P08LogArgument q11EdgeS002G005082P08LogK q11EdgeS002G005082P08LogPositive q11EdgeS002G005082P08LogValue q11EdgeS002G005082P08LogK_exact q11EdgeS002G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08LogArgument = N3.frac (53837906692915938898396577523944486935921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (53837906692915938898396577523944486935921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53837906692915938898396577523944486935920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P08LogPositive.lo = N3.frac (39649944171) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G005082P08LogPositive.hi = N3.frac (317199557029) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P08LogValue.lo = N3.frac (39649944171) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G005082P08LogValue.hi = N3.frac (317199557029) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39649944171 : Int) * 137438953472 = (39649944171 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G005082P08LogPositive.lo = q11EdgeS002G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317199557029 : Int) * 1099511627776 = (317199557029 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P08LogPositive.hi = q11EdgeS002G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P08AtanMagnitude : Rat := ((230072245945153844839 : Rat) / 30077705010000000000)
def q11EdgeS002G005082P08AtanReduced : Rat := ((30077705010000000000 : Rat) / 230072245945153844839)
def q11EdgeS002G005082P08AtanRatio : Rat := ((-109761425905153844839 : Rat) / 950366688790615379356)
def q11EdgeS002G005082P08AtanDown : Rat := ((-126986736265 : Rat) / 1099511627776)
def q11EdgeS002G005082P08AtanUp : Rat := ((-15873342033 : Rat) / 137438953472)
def q11EdgeS002G005082P08AtanIndex : Nat := 1
theorem q11EdgeS002G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P08AtanArgument = q11EdgeS002G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P08AtanArgument = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (230072245945153844839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230072245945153844839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P08AtanMagnitude = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230072245945153844839 : Int) * 30077705010000000000 = (230072245945153844839 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P08AtanArgument = q11EdgeS002G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P08AtanMagnitude = q11EdgeS002G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P08AtanMagnitude = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (230072245945153844839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199994540935153844838 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (230072245945153844839 : Int) = (30077705010000000000 : Int) * 1 * (230072245945153844839 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P08AtanMagnitude) = N3.frac (30077705010000000000) (230072245945153844839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P08AtanReduced = N3.frac (30077705010000000000) (230072245945153844839) := rfl
  have hInt14 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 230072245945153844839 = (30077705010000000000 : Int) * 230072245945153844839 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P08AtanMagnitude) = q11EdgeS002G005082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P08AtanIndex_exact : atIdx q11EdgeS002G005082P08AtanReduced = q11EdgeS002G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P08AtanReduced = N3.frac (30077705010000000000) (230072245945153844839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (230072245945153844839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230072245945153844838 rfl
  have hInt12 : (1 : Int) * 230072245945153844839 ≤ (30077705010000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10549394134846155161 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G005082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (230072245945153844839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230072245945153844838 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (30077705010000000000 : Int) * 8 < (3 : Int) * 230072245945153844839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449595097755461534516 rfl
  have hBridge25 : q11EdgeS002G005082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G005082P08AtanIndex]
theorem q11EdgeS002G005082P08AtanRatio_exact : (q11EdgeS002G005082P08AtanReduced - (q11EdgeS002G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P08AtanReduced * ((q11EdgeS002G005082P08AtanIndex : Rat) / 4)) = q11EdgeS002G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P08AtanReduced = N3.frac (30077705010000000000) (230072245945153844839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G005082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G005082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G005082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920288983780615379356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 4 - (1 : Int) * 230072245945153844839) * (920288983780615379356 : Int) = (-109761425905153844839 : Int) * 230072245945153844839 * 4 := rfl
  have hBridge16 : (q11EdgeS002G005082P08AtanReduced - ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-109761425905153844839) (920288983780615379356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (1 : Int) * (230072245945153844839 : Int) = (7519426252500000000 : Int) * 230072245945153844839 * 4 := rfl
  have hBridge22 : (q11EdgeS002G005082P08AtanReduced * ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (7519426252500000000) (230072245945153844839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 230072245945153844839 + (7519426252500000000 : Int) * 1) * (230072245945153844839 : Int) = (237591672197653844839 : Int) * 1 * 230072245945153844839 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P08AtanReduced * ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (237591672197653844839) (230072245945153844839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920288983780615379356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (230072245945153844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (950366688790615379356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237591672197653844839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-109761425905153844839 : Int) * 230072245945153844839 * (950366688790615379356 : Int) = (-109761425905153844839 : Int) * 920288983780615379356 * (237591672197653844839 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P08AtanReduced - ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P08AtanReduced * ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-109761425905153844839) (950366688790615379356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P08AtanRatio = N3.frac (-109761425905153844839) (950366688790615379356) := rfl
  have hInt35 : (950366688790615379356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (950366688790615379356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-109761425905153844839 : Int) * 950366688790615379356 = (-109761425905153844839 : Int) * 950366688790615379356 := rfl
  have hBridge38 : ((q11EdgeS002G005082P08AtanReduced - ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P08AtanReduced * ((q11EdgeS002G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P08AtanDown_exact : rdn q11EdgeS002G005082P08AtanRatio = q11EdgeS002G005082P08AtanDown := by
  have hBridge1 : q11EdgeS002G005082P08AtanRatio = N3.frac (-109761425905153844839) (950366688790615379356) := rfl
  have hInt2 : 0 < (950366688790615379356 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126986736265 : Int) * 950366688790615379356 ≤ (-109761425905153844839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504688858699470897276 rfl
  have hInt4 : (-109761425905153844839 : Int) * 1099511627776 < ((-126986736265 : Int)+1) * 950366688790615379356 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445677830091144482079 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P08AtanRatio) = N3.frac (-126986736265) 1099511627776 := root129_rdn_cert (-126986736265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126986736265 : Int) * 1099511627776 = (-126986736265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P08AtanRatio) = q11EdgeS002G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P08AtanUp_exact : rup q11EdgeS002G005082P08AtanRatio = q11EdgeS002G005082P08AtanUp := by
  have hBridge1 : q11EdgeS002G005082P08AtanRatio = N3.frac (-109761425905153844839) (950366688790615379356) := rfl
  have hInt2 : 0 < (950366688790615379356 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126986736264 : Int)-1) * 950366688790615379356 < (-109761425905153844839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504688858699470897275 rfl
  have hInt4 : (-109761425905153844839 : Int) * 1099511627776 ≤ (-126986736264 : Int) * 950366688790615379356 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445677830091144482080 rfl
  have hBridge5 : (rup q11EdgeS002G005082P08AtanRatio) = N3.frac (-126986736264) 1099511627776 := root129_rup_cert (-126986736264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P08AtanUp = N3.frac (-15873342033) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126986736264 : Int) * 137438953472 = (-15873342033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P08AtanRatio) = q11EdgeS002G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P08AtanH0 : Rat := ((1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G005082P08AtanH1 : Rat := ((489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G005082P08AtanH2 : Rat := ((1212878745231301310741080094158071061916761119779431919443124141154853355893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G005082P08AtanH3 : Rat := ((143203953086286990978487254792249641567542428144799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G005082P08AtanH4 : Rat := ((13153053335075790926415911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P08AtanP1 : Rat := ((16125631187236666150225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082P08AtanP2 : Rat := ((260035981186779811075006985000812322267550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082P08AtanP3 : Rat := ((4193244328029223508160556338123815126146635487410145123859042640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082P08AtanP4 : Rat := ((67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082P08AtanP5 : Rat := ((1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082P08AtanP6 : Rat := ((17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082P08AtanH6_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 6 0 = q11EdgeS002G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P08AtanH5_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 5 1 = q11EdgeS002G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16125631187236666150225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH6)) = q11EdgeS002G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 5 0 q11EdgeS002G005082P08AtanH6 q11EdgeS002G005082P08AtanH5 q11EdgeS002G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6067a1294e952647 : q11EdgeS002G005082P08AtanH4 = N3.frac (13153053335075790926415911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanH4_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 4 2 = q11EdgeS002G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH4 = N3.frac (13153053335075790926415911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6067a1294e952647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16125631187236666150225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16125631187236666150225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH5) = N3.frac (-16125631187236666150225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16125631187236666150225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13153053335075790926415911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH5)) = N3.frac (13153053335075790926415911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13153053335075790926415911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13153053335075790926415911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH5)) = q11EdgeS002G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 4 1 q11EdgeS002G005082P08AtanH5 q11EdgeS002G005082P08AtanH4 q11EdgeS002G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93585d88ecebafee : q11EdgeS002G005082P08AtanH3 = N3.frac (143203953086286990978487254792249641567542428144799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanH3_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 3 3 = q11EdgeS002G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH3 = N3.frac (143203953086286990978487254792249641567542428144799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93585d88ecebafee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH4 = N3.frac (13153053335075790926415911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6067a1294e952647
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16125631187236666150225 : Int) * (13153053335075790926415911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-212101287067485417668220520951768196913556229975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH4) = N3.frac (-212101287067485417668220520951768196913556229975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-212101287067485417668220520951768196913556229975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143203953086286990978487254792249641567542428144799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH4)) = N3.frac (143203953086286990978487254792249641567542428144799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143203953086286990978487254792249641567542428144799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143203953086286990978487254792249641567542428144799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH4)) = q11EdgeS002G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 3 2 q11EdgeS002G005082P08AtanH4 q11EdgeS002G005082P08AtanH3 q11EdgeS002G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27e8be4349546b06 : q11EdgeS002G005082P08AtanH2 = N3.frac (1212878745231301310741080094158071061916761119779431919443124141154853355893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanH2_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 2 4 = q11EdgeS002G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH2 = N3.frac (1212878745231301310741080094158071061916761119779431919443124141154853355893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27e8be4349546b06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH3 = N3.frac (143203953086286990978487254792249641567542428144799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93585d88ecebafee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16125631187236666150225 : Int) * (143203953086286990978487254792249641567542428144799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2309254132023805932029014771354293910337044151074403707029791268186429775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH3) = N3.frac (-2309254132023805932029014771354293910337044151074403707029791268186429775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2309254132023805932029014771354293910337044151074403707029791268186429775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212878745231301310741080094158071061916761119779431919443124141154853355893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH3)) = N3.frac (1212878745231301310741080094158071061916761119779431919443124141154853355893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212878745231301310741080094158071061916761119779431919443124141154853355893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212878745231301310741080094158071061916761119779431919443124141154853355893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH3)) = q11EdgeS002G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 2 3 q11EdgeS002G005082P08AtanH3 q11EdgeS002G005082P08AtanH2 q11EdgeS002G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_350ae1a44b27397f : q11EdgeS002G005082P08AtanH1 = N3.frac (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanH1_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 1 5 = q11EdgeS002G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH1 = N3.frac (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_350ae1a44b27397f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH2 = N3.frac (1212878745231301310741080094158071061916761119779431919443124141154853355893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27e8be4349546b06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16125631187236666150225 : Int) * (1212878745231301310741080094158071061916761119779431919443124141154853355893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3911687064087669457680791981360075018289980460396013476986894515366275997706729932860923625405185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH2) = N3.frac (-3911687064087669457680791981360075018289980460396013476986894515366275997706729932860923625405185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3911687064087669457680791981360075018289980460396013476986894515366275997706729932860923625405185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH2)) = N3.frac (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH2)) = q11EdgeS002G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 1 4 q11EdgeS002G005082P08AtanH2 q11EdgeS002G005082P08AtanH1 q11EdgeS002G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c18d3393f08191ea : q11EdgeS002G005082P08AtanH0 = N3.frac (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanH0_exact : hsum (-q11EdgeS002G005082P08AtanDown ^ 2) 0 6 = q11EdgeS002G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge8 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (-16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P08AtanH0 = N3.frac (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c18d3393f08191ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P08AtanH1 = N3.frac (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_350ae1a44b27397f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16125631187236666150225 : Int) * (489501318233642559575569222143806463454934764203990776380779716891566480657621237122443318456943871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7893517723501886603818723313532961683748844299731716456888921023711123132056861733322085258245037320031083470368479020975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH1) = N3.frac (-7893517723501886603818723313532961683748844299731716456888921023711123132056861733322085258245037320031083470368479020975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7893517723501886603818723313532961683748844299731716456888921023711123132056861733322085258245037320031083470368479020975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH1)) = N3.frac (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P08AtanDown ^ 2)) * q11EdgeS002G005082P08AtanH1)) = q11EdgeS002G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P08AtanDown ^ 2) 0 5 q11EdgeS002G005082P08AtanH1 q11EdgeS002G005082P08AtanH0 q11EdgeS002G005082P08AtanH1_exact hBridge33
theorem q11EdgeS002G005082P08AtanP0_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_848f76b65e510b44 : q11EdgeS002G005082P08AtanP1 = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP1_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP1 = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_848f76b65e510b44
  have hBridge2 : q11EdgeS002G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP0 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16125631187236666150225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16125631187236666150225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP0 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 0 q11EdgeS002G005082P08AtanP0 q11EdgeS002G005082P08AtanP1 q11EdgeS002G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb2f5b9a2f5b1993 : q11EdgeS002G005082P08AtanP2 = N3.frac (260035981186779811075006985000812322267550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP2_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP2 = N3.frac (260035981186779811075006985000812322267550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb2f5b9a2f5b1993
  have hBridge2 : q11EdgeS002G005082P08AtanP1 = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_848f76b65e510b44
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16125631187236666150225 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (260035981186779811075006985000812322267550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP1 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (260035981186779811075006985000812322267550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260035981186779811075006985000812322267550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (260035981186779811075006985000812322267550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP1 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 1 q11EdgeS002G005082P08AtanP1 q11EdgeS002G005082P08AtanP2 q11EdgeS002G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1034f1095085d2dc : q11EdgeS002G005082P08AtanP3 = N3.frac (4193244328029223508160556338123815126146635487410145123859042640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP3_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP3 = N3.frac (4193244328029223508160556338123815126146635487410145123859042640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1034f1095085d2dc
  have hBridge2 : q11EdgeS002G005082P08AtanP2 = N3.frac (260035981186779811075006985000812322267550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb2f5b9a2f5b1993
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260035981186779811075006985000812322267550625 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4193244328029223508160556338123815126146635487410145123859042640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP2 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (4193244328029223508160556338123815126146635487410145123859042640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4193244328029223508160556338123815126146635487410145123859042640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4193244328029223508160556338123815126146635487410145123859042640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP2 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 2 q11EdgeS002G005082P08AtanP2 q11EdgeS002G005082P08AtanP3 q11EdgeS002G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fc8fdbefe7d9598 : q11EdgeS002G005082P08AtanP4 = N3.frac (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP4_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP4 = N3.frac (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fc8fdbefe7d9598
  have hBridge2 : q11EdgeS002G005082P08AtanP3 = N3.frac (4193244328029223508160556338123815126146635487410145123859042640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1034f1095085d2dc
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4193244328029223508160556338123815126146635487410145123859042640625 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP3 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP3 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 3 q11EdgeS002G005082P08AtanP3 q11EdgeS002G005082P08AtanP4 q11EdgeS002G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cadfc32c64cc9ced : q11EdgeS002G005082P08AtanP5 = N3.frac (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP5_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP5 = N3.frac (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cadfc32c64cc9ced
  have hBridge2 : q11EdgeS002G005082P08AtanP4 = N3.frac (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fc8fdbefe7d9598
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67618711511771303842654909678292338005350511076196729029139081299697608589185836937890625 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP4 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP4 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 4 q11EdgeS002G005082P08AtanP4 q11EdgeS002G005082P08AtanP5 q11EdgeS002G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08de51a210cf80b1 : q11EdgeS002G005082P08AtanP6 = N3.frac (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanP6_exact : (q11EdgeS002G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P08AtanP6 = N3.frac (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08de51a210cf80b1
  have hBridge2 : q11EdgeS002G005082P08AtanP5 = N3.frac (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cadfc32c64cc9ced
  have hBridge3 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-126986736265 : Int) * (-126986736265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16125631187236666150225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P08AtanDown ^ 2) = (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanDown) := pow_two q11EdgeS002G005082P08AtanDown
  have hBridge10 : (q11EdgeS002G005082P08AtanDown ^ 2) = N3.frac (16125631187236666150225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1090394403194978314993434756638008949258982115164547667887813102660996098952386925545787150090107051650869140625 : Int) * (16125631187236666150225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P08AtanP5 * (q11EdgeS002G005082P08AtanDown ^ 2)) = N3.frac (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P08AtanP5 * (q11EdgeS002G005082P08AtanDown ^ 2)) = q11EdgeS002G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P08AtanDown ^ 2) 5 q11EdgeS002G005082P08AtanP5 q11EdgeS002G005082P08AtanP6 q11EdgeS002G005082P08AtanP5_exact hBridge19
def q11EdgeS002G005082P08AtanSeries : QI := ⟨((-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885 : Rat) / (9009 * 2 ^ 520)), ((-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G005082P08AtanShifted : QI := ⟨((1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G005082P08AtanPositive : QI := ⟨((21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G005082P08AtanValue : QI := ⟨((1584178532665 : Rat) / 1099511627776), ((1584178532667 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2863fd215250e1f3 : q11EdgeS002G005082P08AtanSeries.lo = N3.frac (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f378f2c2b5682d7 : q11EdgeS002G005082P08AtanSeries.hi = N3.frac (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanSeries_exact : atser q11EdgeS002G005082P08AtanRatio = q11EdgeS002G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P08AtanRatio q11EdgeS002G005082P08AtanDown q11EdgeS002G005082P08AtanUp q11EdgeS002G005082P08AtanH0 q11EdgeS002G005082P08AtanP6 q11EdgeS002G005082P08AtanSeries
    q11EdgeS002G005082P08AtanDown_exact q11EdgeS002G005082P08AtanUp_exact q11EdgeS002G005082P08AtanH0_exact q11EdgeS002G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08AtanDown = N3.frac (-126986736265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082P08AtanUp = N3.frac (-15873342033) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G005082P08AtanH0 = N3.frac (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c18d3393f08191ea
  have hBridge7 : q11EdgeS002G005082P08AtanP6 = N3.frac (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08de51a210cf80b1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-126986736265 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126986736264 rfl
  have hBridge11 : q11EdgeS002G005082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-126986736265 : Int) * (1781605647790725766027733262884554267226737270130920177934758013058957678925614086145022144564890479865049814706745533888593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-226240286524235372763503860529688805874402018678561222657167988180913284669523504510466917614446450545232373611252613428377379182925145 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) = N3.frac (-226240286524235372763503860529688805874402018678561222657167988180913284669523504510466917614446450545232373611252613428377379182925145) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G005082P08AtanDown) = N3.frac (126986736265) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-126986736265) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (126986736265 : Int) * (17583297994549254203677883169753485981758969878102876173737958474459901965953039284674996833200425284048975147490725102161972900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) = N3.frac (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat)) = N3.frac (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-226240286524235372763503860529688805874402018678561222657167988180913284669523504510466917614446450545232373611252613428377379182925145 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) - (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat))) = N3.frac (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-226240286524235372763503860529688805874402018678561222657167988180913284669523504510466917614446450545232373611252613428377379182925145 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2232845625102729551114885943090968149430000908708729135212414452015761309268233609018208079097332601431364918397944185081857634013981412353515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3555600409608529933443197904484570837597984250219039593921699897551045308105164916071649761405109821978077977008991938256496895620648274694762837543039517213635 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) + (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat))) = N3.frac (-3555600409608529933443197904484570837597984250219039593921699897551045308105164916071649761405109821978077977008991938256496895620648274694762837543039517213635) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15873342033 : Int) * 1099511627776 - (-126986736265 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G005082P08AtanUp - q11EdgeS002G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3555600409608529933443197904484570837597984250219039593921699897551045308105164916071649761405109821978077977008991938256496895620648274694762837543039517213635 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) + (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P08AtanUp - q11EdgeS002G005082P08AtanDown)) = N3.frac (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G005082P08AtanSeries.lo = N3.frac (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2863fd215250e1f3
  have hBridge53 : q11EdgeS002G005082P08AtanSeries.hi = N3.frac (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f378f2c2b5682d7
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) - (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat))) = q11EdgeS002G005082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G005082P08AtanDown * q11EdgeS002G005082P08AtanH0) + (((-q11EdgeS002G005082P08AtanDown) * q11EdgeS002G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P08AtanUp - q11EdgeS002G005082P08AtanDown)) = q11EdgeS002G005082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d2ae705f59f8b5ce : q11EdgeS002G005082P08AtanShifted.lo = N3.frac (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef939723834d670f : q11EdgeS002G005082P08AtanShifted.hi = N3.frac (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanShifted_exact : atanS q11EdgeS002G005082P08AtanReduced = q11EdgeS002G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P08AtanReduced q11EdgeS002G005082P08AtanRatio q11EdgeS002G005082P08AtanIndex q11EdgeS002G005082P08AtanSeries q11EdgeS002G005082P08AtanShifted
    q11EdgeS002G005082P08AtanIndex_exact q11EdgeS002G005082P08AtanRatio_exact q11EdgeS002G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G005082P08AtanSeries.lo = N3.frac (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2863fd215250e1f3
  have hBridge9 : q11EdgeS002G005082P08AtanSeries.hi = N3.frac (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f378f2c2b5682d7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3555600409611624657479590287642416069515108332074149575181170196132449714535658761246295533187209058375706879994575810033396446261171729375506215780561489869885 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G005082P08AtanSeries.lo) = N3.frac (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3555600409580406100753401130472054028154777614970550473254431172452955163055899942076622492933445984295578977840813057434024143354983183881868129380715149018051 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G005082P08AtanSeries.hi) = N3.frac (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G005082P08AtanShifted.lo = N3.frac (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ae705f59f8b5ce
  have hBridge21 : q11EdgeS002G005082P08AtanShifted.hi = N3.frac (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef939723834d670f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G005082P08AtanSeries.lo) = q11EdgeS002G005082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G005082P08AtanSeries.hi) = q11EdgeS002G005082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G005082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_30ec47b40ee7265e : q11EdgeS002G005082P08AtanPositive.lo = N3.frac (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6462caf2325fa023 : q11EdgeS002G005082P08AtanPositive.hi = N3.frac (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P08AtanPositive_exact : atanP q11EdgeS002G005082P08AtanMagnitude = q11EdgeS002G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P08AtanMagnitude q11EdgeS002G005082P08AtanReduced q11EdgeS002G005082P08AtanShifted q11EdgeS002G005082P08AtanPositive
    q11EdgeS002G005082P08AtanReduced_exact q11EdgeS002G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08AtanMagnitude = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (230072245945153844839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199994540935153844838 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P08AtanShifted.lo = N3.frac (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ae705f59f8b5ce
  have hBridge24 : q11EdgeS002G005082P08AtanShifted.hi = N3.frac (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef939723834d670f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1916765051402311824442081882394392402774386939896331600775055047367931930976725120988287153941042136484879873159199595470246794267105797594172745336663196429249013787127848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P08AtanShifted.hi) = N3.frac (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1916765051387425656540072815197318130483869771182512395766968191337236211299279928425480262121568604068679215335407234837749595506351023241291066569584897814774965448774378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P08AtanShifted.lo) = N3.frac (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P08AtanPositive.lo = N3.frac (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ec47b40ee7265e
  have hBridge46 : q11EdgeS002G005082P08AtanPositive.hi = N3.frac (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6462caf2325fa023
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P08AtanShifted.hi) = q11EdgeS002G005082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P08AtanShifted.lo) = q11EdgeS002G005082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P08AtanValue_exact : atanI q11EdgeS002G005082P08AtanArgument = q11EdgeS002G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P08AtanArgument q11EdgeS002G005082P08AtanMagnitude q11EdgeS002G005082P08AtanPositive q11EdgeS002G005082P08AtanValue
    q11EdgeS002G005082P08AtanMagnitude_exact q11EdgeS002G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08AtanArgument = N3.frac (230072245945153844839) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (230072245945153844839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230072245945153844839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P08AtanPositive.lo = N3.frac (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ec47b40ee7265e
  have hBridge10 : q11EdgeS002G005082P08AtanPositive.hi = N3.frac (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6462caf2325fa023
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1584178532665 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4044063105260806551113935429304282217500595381163031897979530772151389460721454528568286382534689634488062545024353715328273862658718187267051419622576553672957197164899991552 rfl
  have hInt13 : (21244607927058185105530886745471006054155045874035594957112727279304685223207976531620318793758845215001796952838653498939982421192626297812931026641951747714235905945018164127 : Int) * 1099511627776 < ((1584178532665 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10700924888007364502360477560055638163659268715237953446247955195437645225183402003903403748347345641398106523628240624532745269452222565741666932903767638327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P08AtanPositive.lo) = N3.frac (1584178532665) 1099511627776 := root129_rdn_cert (1584178532665 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1584178532667 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5666589894338896582285333776341828809232926822088079549216391664075326029894262264615946661346617038101727160969650276459726153978255629564026228137754150813317128443444330495 rfl
  have hInt17 : (21244607927073071273506620752634421181712935107696213764026613455817385869606559154021070859007843030080356061316856035951910465296644043865117801069584750093753546046003354721 : Int) * 1099511627776 ≤ (1584178532667 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9078398098929274471189079213018091571926937274312905795011094303513708656010594267855743469535418237784441907682944063401292978132685123444692124388590041186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G005082P08AtanPositive.hi) = N3.frac (1584178532667) 1099511627776 := root129_rup_cert (1584178532667 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P08AtanValue.lo = N3.frac (1584178532665) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082P08AtanValue.hi = N3.frac (1584178532667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584178532665 : Int) * 1099511627776 = (1584178532665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P08AtanPositive.lo) = q11EdgeS002G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584178532667 : Int) * 1099511627776 = (1584178532667 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P08AtanPositive.hi) = q11EdgeS002G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P08 : EV := ⟨⟨((-840521248477 : Rat) / 1099511627776), ((-840521246379 : Rat) / 1099511627776)⟩, ⟨((39649944171 : Rat) / 274877906944), ((317199557029 : Rat) / 2199023255552)⟩, ⟨((1584178532665 : Rat) / 1099511627776), ((1584178532667 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082P08AtU_exact : edge q11EdgeS002G005082P08U q11EdgeS002G005082Y = q11EdgeS002G005082P08 := by
  refine q11Edge082_exact q11EdgeS002G005082P08U q11EdgeS002G005082Y q11EdgeS002G005082P08LogArgument q11EdgeS002G005082P08AtanArgument q11EdgeS002G005082P08LogValue q11EdgeS002G005082P08AtanValue q11EdgeS002G005082P08
    q11EdgeS002G005082P08LogArgument_exact q11EdgeS002G005082P08AtanArgument_exact q11EdgeS002G005082P08LogValue_exact q11EdgeS002G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P08U = N3.frac (230072245945153844839) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (230072245945153844839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230072245945153844839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P08LogValue.lo = N3.frac (39649944171) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G005082P08LogValue.hi = N3.frac (317199557029) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39649944171 : Int) * (274877906944 : Int) = (39649944171 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) = N3.frac (39649944171) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317199557029 : Int) * (2199023255552 : Int) = (317199557029 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) = N3.frac (317199557029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P08AtanValue.lo = N3.frac (1584178532665) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082P08AtanValue.hi = N3.frac (1584178532667) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39649944171 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235227962773 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235227962773) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230072245945153844839 : Int) * (-235227962773 : Int) * (55212679593841594136967249920000 : Int) = (-54119425704287148813546110178547 : Int) * 200862558245140805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-54119425704287148813546110178547) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1584178532665 : Int) * (345079247461509963356045312 : Int) = (74450710294800811174453125 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.lo) = N3.frac (74450710294800811174453125) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-54119425704287148813546110178547 : Int) * 345079247461509963356045312 + (74450710294800811174453125 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (-42207312057119019025633610178547 : Int) * 55212679593841594136967249920000 * 345079247461509963356045312 := rfl
  have hBridge57 : ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.lo)) = N3.frac (-42207312057119019025633610178547) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317199557029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881823698523 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881823698523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230072245945153844839 : Int) * (-1881823698523 : Int) * (441701436750732753095737999360000 : Int) = (-432955404792002698103160655472797 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-432955404792002698103160655472797) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1584178532667 : Int) * (345079247461509963356045312 : Int) = (74450710294894804002609375 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.hi) = N3.frac (74450710294894804002609375) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-432955404792002698103160655472797 : Int) * 345079247461509963356045312 + (74450710294894804002609375 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (-337658495614537348979820655472797 : Int) * 441701436750732753095737999360000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.hi)) = N3.frac (-337658495614537348979820655472797) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-840521248477 : Int) * 55212679593841594136967249920000 ≤ (-42207312057119019025633610178547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3794286732912044030024407318528 rfl
  have hInt80 : (-42207312057119019025633610178547 : Int) * 1099511627776 < ((-840521248477 : Int)+1) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51418392860929550106942842601471 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.lo))) = N3.frac (-840521248477) 1099511627776 := root129_rdn_cert (-840521248477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-840521246379 : Int)-1) * 441701436750732753095737999360000 < (-337658495614537348979820655472797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27312984368124812552529959190527 rfl
  have hInt84 : (-337658495614537348979820655472797 : Int) * 1099511627776 ≤ (-840521246379 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414388452382607940543208040169472 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.hi))) = N3.frac (-840521246379) 1099511627776 := root129_rup_cert (-840521246379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P08.g.lo = N3.frac (-840521248477) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-840521248477 : Int) * 1099511627776 = (-840521248477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.lo))) = q11EdgeS002G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P08.g.hi = N3.frac (-840521246379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-840521246379 : Int) * 1099511627776 = (-840521246379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P08AtanValue.hi))) = q11EdgeS002G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P08.l.lo = N3.frac (39649944171) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39649944171 : Int) * 274877906944 = (39649944171 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.lo) = q11EdgeS002G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P08.l.hi = N3.frac (317199557029) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317199557029 : Int) * 2199023255552 = (317199557029 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P08LogValue.hi) = q11EdgeS002G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P08.a.lo = N3.frac (1584178532665) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1584178532665 : Int) * 1099511627776 = (1584178532665 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082P08AtanValue.lo = q11EdgeS002G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P08.a.hi = N3.frac (1584178532667) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1584178532667 : Int) * 1099511627776 = (1584178532667 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082P08AtanValue.hi = q11EdgeS002G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P08_exact : edge (q11EdgeS002G005082X - pinnedEdge 8) q11EdgeS002G005082Y = q11EdgeS002G005082P08 := by
  rw [q11EdgeS002G005082P08U_exact]
  exact q11EdgeS002G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
