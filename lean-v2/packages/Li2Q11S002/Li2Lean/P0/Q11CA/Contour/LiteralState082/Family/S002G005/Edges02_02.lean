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
def q11EdgeS002G005082P02U : Rat := ((380719164629009448589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082P02LogArgument : Rat := ((145851750654479378325563005606237834090921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082P02AtanArgument : Rat := ((380719164629009448589 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082P02U_exact : q11EdgeS002G005082X - pinnedEdge 2 = q11EdgeS002G005082P02U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (16 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (380719164629009448589 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 2) = N3.frac (380719164629009448589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P02U = N3.frac (380719164629009448589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380719164629009448589 : Int) * 200862558245140805000 = (380719164629009448589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 2) = q11EdgeS002G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P02LogArgument_exact : q11EdgeS002G005082P02U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P02LogArgument := by
  have hBridge1 : q11EdgeS002G005082P02U = N3.frac (380719164629009448589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380719164629009448589 : Int) * (380719164629009448589 : Int) * (40345767304782582385052394276048025000000 : Int) = (144947082315810799225463005606237834090921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082P02U * q11EdgeS002G005082P02U) = N3.frac (144947082315810799225463005606237834090921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02U ^ 2) = (q11EdgeS002G005082P02U * q11EdgeS002G005082P02U) := pow_two q11EdgeS002G005082P02U
  have hBridge8 : (q11EdgeS002G005082P02U ^ 2) = N3.frac (144947082315810799225463005606237834090921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144947082315810799225463005606237834090921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P02U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P02LogArgument = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 = (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P02U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P02AtanArgument_exact : q11EdgeS002G005082P02U / q11EdgeS002G005082Y = q11EdgeS002G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P02U = N3.frac (380719164629009448589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380719164629009448589 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (380719164629009448589 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P02U / q11EdgeS002G005082Y) = N3.frac (380719164629009448589) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P02AtanArgument = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380719164629009448589 : Int) * 30077705010000000000 = (380719164629009448589 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P02U / q11EdgeS002G005082Y) = q11EdgeS002G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P02LogK : Int := 2
def q11EdgeS002G005082P02LogDown : Rat := ((124211988711 : Rat) / 137438953472)
def q11EdgeS002G005082P02LogUp : Rat := ((993695909689 : Rat) / 1099511627776)
def q11EdgeS002G005082P02LogY : Rat := ((-13226964761 : Rat) / 261650942183)
theorem q11EdgeS002G005082P02LogK_exact : logRed q11EdgeS002G005082P02LogArgument = q11EdgeS002G005082P02LogK := by
  have hBridge1 : q11EdgeS002G005082P02LogArgument = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19874473648058044593708009558561324427481 : Int) * 145851750654479378325563005606237834090921 + (-71847109834541883688194494634016370492737 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P02LogArgument.num = (145851750654479378325563005606237834090921 : Int) ∧ q11EdgeS002G005082P02LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (19874473648058044593708009558561324427481) (-71847109834541883688194494634016370492737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145851750654479378325563005606237834090921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145851750654479378325563005606237834090921 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145851750654479378325563005606237834090921 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145851750654479378325563005606237834090921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P02LogArgument / pow2z (2 : Int)) = N3.frac (145851750654479378325563005606237834090921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161383069219130329540209577104192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161383069219130329540209577104192099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145851750654479378325563005606237834090921 : Int) * 3 ≤ (4 : Int) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207977024913083183184149291598054897727237 rfl
  have hBridge42 : (q11EdgeS002G005082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161383069219130329540209577104192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161383069219130329540209577104192099999999 rfl
  have hInt45 : (2 : Int) * 161383069219130329540209577104192100000000 ≤ (145851750654479378325563005606237834090921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114789113525177475896269862610329302272763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145851750654479378325563005606237834090921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G005082P02LogDown_exact : rdn (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK) = q11EdgeS002G005082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogArgument = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145851750654479378325563005606237834090921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK) = N3.frac (145851750654479378325563005606237834090921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993695909688 : Int) * 161383069219130329540209577104192100000000 ≤ (145851750654479378325563005606237834090921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140709983874539071041629092902109093021696 rfl
  have hInt18 : (145851750654479378325563005606237834090921 : Int) * 1099511627776 < ((993695909688 : Int)+1) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20673085344591258498580484202083006978303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK)) = N3.frac (993695909688) 1099511627776 := root129_rdn_cert (993695909688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P02LogDown = N3.frac (124211988711) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993695909688 : Int) * 137438953472 = (124211988711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK)) = q11EdgeS002G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P02LogUp_exact : rup (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK) = q11EdgeS002G005082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogArgument = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145851750654479378325563005606237834090921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (145851750654479378325563005606237834090921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK) = N3.frac (145851750654479378325563005606237834090921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993695909689 : Int)-1) * 161383069219130329540209577104192100000000 < (145851750654479378325563005606237834090921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140709983874539071041629092902109093021695 rfl
  have hInt18 : (145851750654479378325563005606237834090921 : Int) * 1099511627776 ≤ (993695909689 : Int) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20673085344591258498580484202083006978304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK)) = N3.frac (993695909689) 1099511627776 := root129_rup_cert (993695909689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P02LogUp = N3.frac (993695909689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993695909689 : Int) * 1099511627776 = (993695909689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P02LogArgument / pow2z q11EdgeS002G005082P02LogK)) = q11EdgeS002G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P02LogY_exact : logCoordinate q11EdgeS002G005082P02LogDown = q11EdgeS002G005082P02LogY := by
  have hBridge1 : q11EdgeS002G005082P02LogDown = N3.frac (124211988711) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((124211988711 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-13226964761 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P02LogDown - (1 : Rat)) = N3.frac (-13226964761) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((124211988711 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (261650942183 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P02LogDown + (1 : Rat)) = N3.frac (261650942183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13226964761 : Int) * 137438953472 * (261650942183 : Int) = (-13226964761 : Int) * 137438953472 * (261650942183 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P02LogDown - (1 : Rat)) / (q11EdgeS002G005082P02LogDown + (1 : Rat))) = N3.frac (-13226964761) (261650942183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P02LogDown = ((q11EdgeS002G005082P02LogDown - (1 : Rat)) / (q11EdgeS002G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P02LogDown = N3.frac (-13226964761) (261650942183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt23 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13226964761 : Int) * 261650942183 = (-13226964761 : Int) * 261650942183 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P02LogDown = q11EdgeS002G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P02LogH0 : Rat := ((5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612 : Rat) / 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785)
def q11EdgeS002G005082P02LogH1 : Rat := ((25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387 : Rat) / 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065)
def q11EdgeS002G005082P02LogH2 : Rat := ((222772022647149020465310273376284771469656881541013565606889505073648992 : Rat) / 1111826590834640834449379249931833694178324677262466379324001931948010585)
def q11EdgeS002G005082P02LogH3 : Rat := ((464931058682106955190611791565703082155296559375 : Rat) / 3248048057515846571694893809408098653795514680853)
def q11EdgeS002G005082P02LogH4 : Rat := ((754647944368866318944468 : Rat) / 6777660338979909271743411)
def q11EdgeS002G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P02LogP1 : Rat := ((174952596788735787121 : Rat) / 68461215545251608805489)
def q11EdgeS002G005082P02LogP2 : Rat := ((30608411123121963651948774117383429468641 : Rat) / 4686938033933400536356268123244009601436529121)
def q11EdgeS002G005082P02LogP3 : Rat := ((5355021009567412405244852134756807751967094832946945921172561 : Rat) / 320873474988352333174424025954353158493022994880942678015584973145169)
def q11EdgeS002G005082P02LogP4 : Rat := ((936874831482056348330835991773863622120235271763295598336812306087416319602386881 : Rat) / 21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641)
def q11EdgeS002G005082P02LogP5 : Rat := ((163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601 : Rat) / 1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449)
def q11EdgeS002G005082P02LogP6 : Rat := ((28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721 : Rat) / 102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561)
theorem q11EdgeS002G005082P02LogH6_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 6 0 = q11EdgeS002G005082P02LogH6 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P02LogH5_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 5 1 = q11EdgeS002G005082P02LogH5 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68461215545251608805489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH6)) = q11EdgeS002G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 5 0 q11EdgeS002G005082P02LogH6 q11EdgeS002G005082P02LogH5 q11EdgeS002G005082P02LogH6_exact hBridge32
theorem q11EdgeS002G005082P02LogH4_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 4 2 = q11EdgeS002G005082P02LogH4 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH4 = N3.frac (754647944368866318944468) (6777660338979909271743411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (753073370997767696860379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (1 : Int) * (753073370997767696860379 : Int) = (174952596788735787121 : Int) * 68461215545251608805489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH5) = N3.frac (174952596788735787121) (753073370997767696860379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (753073370997767696860379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6777660338979909271743411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 753073370997767696860379 + (174952596788735787121 : Int) * 9) * (6777660338979909271743411 : Int) = (754647944368866318944468 : Int) * 9 * 753073370997767696860379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH5)) = N3.frac (754647944368866318944468) (6777660338979909271743411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6777660338979909271743411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6777660338979909271743411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (754647944368866318944468 : Int) * 6777660338979909271743411 = (754647944368866318944468 : Int) * 6777660338979909271743411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH5)) = q11EdgeS002G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 4 1 q11EdgeS002G005082P02LogH5 q11EdgeS002G005082P02LogH4 q11EdgeS002G005082P02LogH5_exact hBridge32
theorem q11EdgeS002G005082P02LogH3_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 3 3 = q11EdgeS002G005082P02LogH3 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH3 = N3.frac (464931058682106955190611791565703082155296559375) (3248048057515846571694893809408098653795514680853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH4 = N3.frac (754647944368866318944468) (6777660338979909271743411) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6777660338979909271743411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464006865359406653099270544201156950542216382979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (754647944368866318944468 : Int) * (464006865359406653099270544201156950542216382979 : Int) = (132027617528614584477321052078018801868596628 : Int) * 68461215545251608805489 * 6777660338979909271743411 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH4) = N3.frac (132027617528614584477321052078018801868596628) (464006865359406653099270544201156950542216382979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (464006865359406653099270544201156950542216382979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3248048057515846571694893809408098653795514680853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 464006865359406653099270544201156950542216382979 + (132027617528614584477321052078018801868596628 : Int) * 7) * (3248048057515846571694893809408098653795514680853 : Int) = (464931058682106955190611791565703082155296559375 : Int) * 7 * 464006865359406653099270544201156950542216382979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH4)) = N3.frac (464931058682106955190611791565703082155296559375) (3248048057515846571694893809408098653795514680853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3248048057515846571694893809408098653795514680853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3248048057515846571694893809408098653795514680853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (464931058682106955190611791565703082155296559375 : Int) * 3248048057515846571694893809408098653795514680853 = (464931058682106955190611791565703082155296559375 : Int) * 3248048057515846571694893809408098653795514680853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH4)) = q11EdgeS002G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 3 2 q11EdgeS002G005082P02LogH4 q11EdgeS002G005082P02LogH3 q11EdgeS002G005082P02LogH4_exact hBridge32
theorem q11EdgeS002G005082P02LogH2_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 2 4 = q11EdgeS002G005082P02LogH2 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH2 = N3.frac (222772022647149020465310273376284771469656881541013565606889505073648992) (1111826590834640834449379249931833694178324677262466379324001931948010585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH3 = N3.frac (464931058682106955190611791565703082155296559375) (3248048057515846571694893809408098653795514680853) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3248048057515846571694893809408098653795514680853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222365318166928166889875849986366738835664935452493275864800386389602117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (464931058682106955190611791565703082155296559375 : Int) * (222365318166928166889875849986366738835664935452493275864800386389602117 : Int) = (81340896044170715086884677983606526798389217704057948417823736809375 : Int) * 68461215545251608805489 * 3248048057515846571694893809408098653795514680853 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH3) = N3.frac (81340896044170715086884677983606526798389217704057948417823736809375) (222365318166928166889875849986366738835664935452493275864800386389602117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222365318166928166889875849986366738835664935452493275864800386389602117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1111826590834640834449379249931833694178324677262466379324001931948010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222365318166928166889875849986366738835664935452493275864800386389602117 + (81340896044170715086884677983606526798389217704057948417823736809375 : Int) * 5) * (1111826590834640834449379249931833694178324677262466379324001931948010585 : Int) = (222772022647149020465310273376284771469656881541013565606889505073648992 : Int) * 5 * 222365318166928166889875849986366738835664935452493275864800386389602117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH3)) = N3.frac (222772022647149020465310273376284771469656881541013565606889505073648992) (1111826590834640834449379249931833694178324677262466379324001931948010585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1111826590834640834449379249931833694178324677262466379324001931948010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1111826590834640834449379249931833694178324677262466379324001931948010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222772022647149020465310273376284771469656881541013565606889505073648992 : Int) * 1111826590834640834449379249931833694178324677262466379324001931948010585 = (222772022647149020465310273376284771469656881541013565606889505073648992 : Int) * 1111826590834640834449379249931833694178324677262466379324001931948010585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH3)) = q11EdgeS002G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 2 3 q11EdgeS002G005082P02LogH3 q11EdgeS002G005082P02LogH2 q11EdgeS002G005082P02LogH3_exact hBridge32
theorem q11EdgeS002G005082P02LogH1_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 1 5 = q11EdgeS002G005082P02LogH1 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH1 = N3.frac (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387) (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH2 = N3.frac (222772022647149020465310273376284771469656881541013565606889505073648992) (1111826590834640834449379249931833694178324677262466379324001931948010585) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1111826590834640834449379249931833694178324677262466379324001931948010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (222772022647149020465310273376284771469656881541013565606889505073648992 : Int) * (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) = (38974543853997779760399480975941341750814866094630228204187224510878830187921892780788232032 : Int) * 68461215545251608805489 * 1111826590834640834449379249931833694178324677262466379324001931948010585 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH2) = N3.frac (38974543853997779760399480975941341750814866094630228204187224510878830187921892780788232032) (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 + (38974543853997779760399480975941341750814866094630228204187224510878830187921892780788232032 : Int) * 3) * (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) = (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387 : Int) * 3 * 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH2)) = N3.frac (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387) (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387 : Int) * 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 = (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387 : Int) * 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH2)) = q11EdgeS002G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 1 4 q11EdgeS002G005082P02LogH2 q11EdgeS002G005082P02LogH1 q11EdgeS002G005082P02LogH2_exact hBridge32
theorem q11EdgeS002G005082P02LogH0_exact : hsum (q11EdgeS002G005082P02LogY ^ 2) 0 6 = q11EdgeS002G005082P02LogH0 := by
  have hBridge1 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt2 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge6 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge8 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P02LogH0 = N3.frac (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612) (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P02LogH1 = N3.frac (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387) (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065) := rfl
  have hInt19 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174952596788735787121 : Int) * (25411307838544868773203207933279889211200411151936590807743336644285848592531625571161380932387 : Int) * (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) = (4445774294151381544159960718563197253829649275494489088405966921846471587200035682326528026021629114475581326387827 : Int) * 68461215545251608805489 * 76116999884072612980328425356911843608348788857525881738617448259324909287031111035141778101065 := rfl
  have hBridge23 : ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH1) = N3.frac (4445774294151381544159960718563197253829649275494489088405966921846471587200035682326528026021629114475581326387827) (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 + (4445774294151381544159960718563197253829649275494489088405966921846471587200035682326528026021629114475581326387827 : Int) * 1) * (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) = (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612 : Int) * 1 * 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH1)) = N3.frac (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612) (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612 : Int) * 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 = (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612 : Int) * 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P02LogY ^ 2) * q11EdgeS002G005082P02LogH1)) = q11EdgeS002G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 0 5 q11EdgeS002G005082P02LogH1 q11EdgeS002G005082P02LogH0 q11EdgeS002G005082P02LogH1_exact hBridge32
theorem q11EdgeS002G005082P02LogP0_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P02LogP0 := by
  have hBridge1 : q11EdgeS002G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P02LogP1_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P02LogP1 := by
  have hBridge1 : q11EdgeS002G005082P02LogP1 = N3.frac (174952596788735787121) (68461215545251608805489) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (174952596788735787121 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 1 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP0 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174952596788735787121 : Int) * 68461215545251608805489 = (174952596788735787121 : Int) * 68461215545251608805489 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP0 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 0 q11EdgeS002G005082P02LogP0 q11EdgeS002G005082P02LogP1 q11EdgeS002G005082P02LogP0_exact hBridge19
theorem q11EdgeS002G005082P02LogP2_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P02LogP2 := by
  have hBridge1 : q11EdgeS002G005082P02LogP2 = N3.frac (30608411123121963651948774117383429468641) (4686938033933400536356268123244009601436529121) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP1 = N3.frac (174952596788735787121) (68461215545251608805489) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4686938033933400536356268123244009601436529121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174952596788735787121 : Int) * (174952596788735787121 : Int) * (4686938033933400536356268123244009601436529121 : Int) = (30608411123121963651948774117383429468641 : Int) * 68461215545251608805489 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP1 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (30608411123121963651948774117383429468641) (4686938033933400536356268123244009601436529121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4686938033933400536356268123244009601436529121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4686938033933400536356268123244009601436529121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30608411123121963651948774117383429468641 : Int) * 4686938033933400536356268123244009601436529121 = (30608411123121963651948774117383429468641 : Int) * 4686938033933400536356268123244009601436529121 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP1 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 1 q11EdgeS002G005082P02LogP1 q11EdgeS002G005082P02LogP2 q11EdgeS002G005082P02LogP1_exact hBridge19
theorem q11EdgeS002G005082P02LogP3_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P02LogP3 := by
  have hBridge1 : q11EdgeS002G005082P02LogP3 = N3.frac (5355021009567412405244852134756807751967094832946945921172561) (320873474988352333174424025954353158493022994880942678015584973145169) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP2 = N3.frac (30608411123121963651948774117383429468641) (4686938033933400536356268123244009601436529121) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (4686938033933400536356268123244009601436529121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (320873474988352333174424025954353158493022994880942678015584973145169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30608411123121963651948774117383429468641 : Int) * (174952596788735787121 : Int) * (320873474988352333174424025954353158493022994880942678015584973145169 : Int) = (5355021009567412405244852134756807751967094832946945921172561 : Int) * 4686938033933400536356268123244009601436529121 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP2 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (5355021009567412405244852134756807751967094832946945921172561) (320873474988352333174424025954353158493022994880942678015584973145169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (320873474988352333174424025954353158493022994880942678015584973145169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320873474988352333174424025954353158493022994880942678015584973145169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5355021009567412405244852134756807751967094832946945921172561 : Int) * 320873474988352333174424025954353158493022994880942678015584973145169 = (5355021009567412405244852134756807751967094832946945921172561 : Int) * 320873474988352333174424025954353158493022994880942678015584973145169 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP2 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 2 q11EdgeS002G005082P02LogP2 q11EdgeS002G005082P02LogP3 q11EdgeS002G005082P02LogP2_exact hBridge19
theorem q11EdgeS002G005082P02LogP4_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P02LogP4 := by
  have hBridge1 : q11EdgeS002G005082P02LogP4 = N3.frac (936874831482056348330835991773863622120235271763295598336812306087416319602386881) (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP3 = N3.frac (5355021009567412405244852134756807751967094832946945921172561) (320873474988352333174424025954353158493022994880942678015584973145169) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (320873474988352333174424025954353158493022994880942678015584973145169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5355021009567412405244852134756807751967094832946945921172561 : Int) * (174952596788735787121 : Int) * (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 : Int) = (936874831482056348330835991773863622120235271763295598336812306087416319602386881 : Int) * 320873474988352333174424025954353158493022994880942678015584973145169 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP3 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (936874831482056348330835991773863622120235271763295598336812306087416319602386881) (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (936874831482056348330835991773863622120235271763295598336812306087416319602386881 : Int) * 21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 = (936874831482056348330835991773863622120235271763295598336812306087416319602386881 : Int) * 21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP3 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 3 q11EdgeS002G005082P02LogP3 q11EdgeS002G005082P02LogP4 q11EdgeS002G005082P02LogP3_exact hBridge19
theorem q11EdgeS002G005082P02LogP5_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P02LogP5 := by
  have hBridge1 : q11EdgeS002G005082P02LogP5 = N3.frac (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601) (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP4 = N3.frac (936874831482056348330835991773863622120235271763295598336812306087416319602386881) (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (936874831482056348330835991773863622120235271763295598336812306087416319602386881 : Int) * (174952596788735787121 : Int) * (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 : Int) = (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601 : Int) * 21967388133931490037612821170825928891298351762633732103497099064740233560470739115481032641 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP4 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601) (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601 : Int) * 1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 = (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601 : Int) * 1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP4 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 4 q11EdgeS002G005082P02LogP4 q11EdgeS002G005082P02LogP5 q11EdgeS002G005082P02LogP4_exact hBridge19
theorem q11EdgeS002G005082P02LogP6_exact : (q11EdgeS002G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P02LogP6 := by
  have hBridge1 : q11EdgeS002G005082P02LogP6 = N3.frac (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721) (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561) := rfl
  have hBridge2 : q11EdgeS002G005082P02LogP5 = N3.frac (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601) (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449) := rfl
  have hBridge3 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hInt4 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge8 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge10 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge9.trans hBridge8
  have hInt11 : (1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163908684633794993201613968499468966127613189954065936420328894665920400759100763302102594335899159601 : Int) * (174952596788735787121 : Int) * (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 : Int) = (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721 : Int) * 1503914094003286256016123242389178849117882217308787042838611958352577975632286051494638534112064735395438228966449 * 68461215545251608805489 := rfl
  have hBridge15 : (q11EdgeS002G005082P02LogP5 * (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721) (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721 : Int) * 102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 = (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721 : Int) * 102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 := rfl
  have hBridge19 : (q11EdgeS002G005082P02LogP5 * (q11EdgeS002G005082P02LogY ^ 2)) = q11EdgeS002G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02LogY ^ 2) 5 q11EdgeS002G005082P02LogP5 q11EdgeS002G005082P02LogP6 q11EdgeS002G005082P02LogP5_exact hBridge19
def q11EdgeS002G005082P02LogPositive : QI := ⟨((1412987021417 : Rat) / 1099511627776), ((1412987021419 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P02LogPositive_exact : logPos q11EdgeS002G005082P02LogArgument q11EdgeS002G005082P02LogK = q11EdgeS002G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P02LogArgument q11EdgeS002G005082P02LogK q11EdgeS002G005082P02LogDown q11EdgeS002G005082P02LogUp q11EdgeS002G005082P02LogY q11EdgeS002G005082P02LogH0 q11EdgeS002G005082P02LogP6 q11EdgeS002G005082P02LogPositive
    q11EdgeS002G005082P02LogDown_exact q11EdgeS002G005082P02LogUp_exact q11EdgeS002G005082P02LogY_exact q11EdgeS002G005082P02LogH0_exact q11EdgeS002G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02LogDown = N3.frac (124211988711) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G005082P02LogUp = N3.frac (993695909689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P02LogY = N3.frac (-13226964761) (261650942183) := rfl
  have hBridge7 : q11EdgeS002G005082P02LogH0 = N3.frac (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612) (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785) := rfl
  have hBridge8 : q11EdgeS002G005082P02LogP6 = N3.frac (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721) (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (124211988711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124211988710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (261650942183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261650942182 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13226964761 : Int) * 1 < (0 : Int) * 261650942183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13226964760 rfl
  have hBridge16 : q11EdgeS002G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P02LogY) = N3.frac (13226964761) (261650942183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13226964761) (261650942183))
  have hInt18 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13226964761 : Int) * (5215508110015538258640026995597067909447291532250441592524196402613529157153071204111249048724325937259669044695133612 : Int) * (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) = (-68985341981885235709478940854851119393183264083970285971006266857212118463509703899703329491171431175611939360705066274110646732 : Int) * 261650942183 * 5211062335721386877095867034878504712193461882974947103435790435691682685565871168428922520698304308145193463368745785 := rfl
  have hBridge22 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0) = N3.frac (-68985341981885235709478940854851119393183264083970285971006266857212118463509703899703329491171431175611939360705066274110646732) (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68985341981885235709478940854851119393183264083970285971006266857212118463509703899703329491171431175611939360705066274110646732 : Int) * (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) = (-137970683963770471418957881709702238786366528167940571942012533714424236927019407799406658982342862351223878721410132548221293464 : Int) * 1 * 1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) = N3.frac (-137970683963770471418957881709702238786366528167940571942012533714424236927019407799406658982342862351223878721410132548221293464) (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26939525262716465508492028768743081226564002255573448914652395871212755475063592429695642747508032134337524711022884520595583779028293265424465518663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13226964761 : Int) * (28676250012908388783028766779068157537479149135480033043349373492435378682189674791945487584636254824234854111177139298721 : Int) * (26939525262716465508492028768743081226564002255573448914652395871212755475063592429695642747508032134337524711022884520595583779028293265424465518663 : Int) = (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 261650942183 * 102959786951100770340206104805406601773956518493785533668323820557502507722829576193223987338627821379556253990341414633099638911948038561 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) = N3.frac (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681) (26939525262716465508492028768743081226564002255573448914652395871212755475063592429695642747508032134337524711022884520595583779028293265424465518663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (261650942183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13226964761 : Int) * (-13226964761 : Int) * (68461215545251608805489 : Int) = (174952596788735787121 : Int) * 261650942183 * 261650942183 := rfl
  have hBridge37 : (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) = N3.frac (174952596788735787121) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P02LogY ^ 2) = (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogY) := pow_two q11EdgeS002G005082P02LogY
  have hBridge39 : (q11EdgeS002G005082P02LogY ^ 2) = N3.frac (174952596788735787121) (68461215545251608805489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 68461215545251608805489 - (174952596788735787121 : Int) * 1) * (68461215545251608805489 : Int) = (68286262948462873018368 : Int) * 1 * 68461215545251608805489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2)) = N3.frac (68286262948462873018368) (68461215545251608805489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26939525262716465508492028768743081226564002255573448914652395871212755475063592429695642747508032134337524711022884520595583779028293265424465518663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68461215545251608805489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26870681321465485291564789835490010239884192388403790596269212258000695780140163260003243309401838212456154481049745224884357900692582705876179091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68286262948462873018368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 68461215545251608805489 * (26870681321465485291564789835490010239884192388403790596269212258000695780140163260003243309401838212456154481049745224884357900692582705876179091456 : Int) = (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 26939525262716465508492028768743081226564002255573448914652395871212755475063592429695642747508032134337524711022884520595583779028293265424465518663 * (68286262948462873018368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))) = N3.frac (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681) (26870681321465485291564789835490010239884192388403790596269212258000695780140163260003243309401838212456154481049745224884357900692582705876179091456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26870681321465485291564789835490010239884192388403790596269212258000695780140163260003243309401838212456154481049745224884357900692582705876179091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * (13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 : Int) = (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 1 * 26870681321465485291564789835490010239884192388403790596269212258000695780140163260003243309401838212456154481049745224884357900692582705876179091456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2)))) = N3.frac (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681) (13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G005082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((993695909689 : Int) * 137438953472 - (124211988711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993695909688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (124211988711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (993695909688 : Int) = (1 : Int) * 1099511627776 * (124211988711 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) / q11EdgeS002G005082P02LogDown) = N3.frac (1) (993695909688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-137970683963770471418957881709702238786366528167940571942012533714424236927019407799406658982342862351223878721410132548221293464 : Int) * 13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 - (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655) * (574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920 : Int) = (-58157422248946313903165066887032539032158713921184054702116099845544188449450490403432403160712619079889921311607448811078829254747507473924456970161 : Int) * 1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 * 13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) = N3.frac (-58157422248946313903165066887032539032158713921184054702116099845544188449450490403432403160712619079889921311607448811078829254747507473924456970161) (574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58157422248946313903165066887032539032158713921184054702116099845544188449450490403432403160712619079889921311607448811078829254747507473924456970161 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920) * (54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000 : Int) = (70437727439386993005553335644422619486877452688219126590953767682744449817884235823799317929958706292357951466935157672164578570217046090207258757986075606038716703 : Int) * 574734017153567324291802449259091885686411892751969965531313706629459326408553491950069370784428206210867748622452883976693210653702463431240497233920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogK : Rat) * L2.lo)) = N3.frac (70437727439386993005553335644422619486877452688219126590953767682744449817884235823799317929958706292357951466935157672164578570217046090207258757986075606038716703) (54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-137970683963770471418957881709702238786366528167940571942012533714424236927019407799406658982342862351223878721410132548221293464 : Int) * 13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 + (379299748398365053554409173036021992165433242387258011883497748595870253899013446791112970914946747563170664116515997732970919370681 : Int) * 1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655) * (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) = (-523416800240516533067679335242201614394365187553722524935448260421228545751787994810796126206059542562021687295471415658298093575409312877712197307079 : Int) * 1363479369915845533375585632491251280879624550252892196598561323942068845974977925728622661408218641316637830853245231800259948655 * 13435340660732742645782394917745005119942096194201895298134606129000347890070081630001621654700919106228077240524872612442178950346291352938089545728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) = N3.frac (-523416800240516533067679335242201614394365187553722524935448260421228545751787994810796126206059542562021687295471415658298093575409312877712197307079) (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993695909688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-523416800240516533067679335242201614394365187553722524935448260421228545751787994810796126206059542562021687295471415658298093575409312877712197307079 : Int) * 993695909688 + (1 : Int) * 5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280) * (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) = (-523416800235311111465404452719503110593123054880392660441141699964513502794470974817869022716880563627023660299851403334572699756698152269914984696519 : Int) * 5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 * 993695909688 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) / q11EdgeS002G005082P02LogDown)) = N3.frac (-523416800235311111465404452719503110593123054880392660441141699964513502794470974817869022716880563627023660299851403334572699756698152269914984696519) (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-523416800235311111465404452719503110593123054880392660441141699964513502794470974817869022716880563627023660299851403334572699756698152269914984696519 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280) * (493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000 : Int) = (633939546954979392592871176192693928826335800094329145946645071398549044774203045579739598979957695748947591661844762219354672003477612095322665803333024374270547433 : Int) * 5172606154382105918626222043331826971177707034767729689781823359665133937676981427550624337059853855897809737602075955790238895883322170881164475105280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) / q11EdgeS002G005082P02LogDown)) + ((q11EdgeS002G005082P02LogK : Rat) * L2.hi)) = N3.frac (633939546954979392592871176192693928826335800094329145946645071398549044774203045579739598979957695748947591661844762219354672003477612095322665803333024374270547433) (493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412987021417 : Int) * 54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000 ≤ (70437727439386993005553335644422619486877452688219126590953767682744449817884235823799317929958706292357951466935157672164578570217046090207258757986075606038716703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19488224219328794153953940129889711017191964840075694083460610437678675105960024456392329406915508186953038471762375887797105544379182124244365137835097393649942528 rfl
  have hInt115 : (70437727439386993005553335644422619486877452688219126590953767682744449817884235823799317929958706292357951466935157672164578570217046090207258757986075606038716703 : Int) * 1099511627776 < ((1412987021417 : Int)+1) * 54810907092434627942257161069783390587464513087460514596110697424837048188071583933836876944010563489043021070714271924657174172754522650836992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35322682873105833788303220939893679570272548247384820512650086987158373082111559477444547537095055302089982598951896036860068628375340526592626862164902606350057471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogK : Rat) * L2.lo))) = N3.frac (1412987021417) 1099511627776 := root129_rdn_cert (1412987021417 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412987021419 : Int)-1) * 493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000 < (633939546954979392592871176192693928826335800094329145946645071398549044774203045579739598979957695748947591661844762219354672003477612095322665803333024374270547433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227954496224719547135504344723748773260570602919886124002108184746485678178240644014795116947401749310949329747737980506984247650555796794092411971293460672448299007 rfl
  have hInt119 : (633939546954979392592871176192693928826335800094329145946645071398549044774203045579739598979957695748947591661844762219354672003477612095322665803333024374270547433 : Int) * 1099511627776 ≤ (1412987021419 : Int) * 493298163831911651480314449628050515287180617787144631364996276823533433692644255404531892496095071401387189636428447321914567554790703857532928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265343667607192104344810104904301742026610014867258507362888092077047755514403611389736775548693322090437859888690466814930319904234907063440516028706539327551700992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) / q11EdgeS002G005082P02LogDown)) + ((q11EdgeS002G005082P02LogK : Rat) * L2.hi))) = N3.frac (1412987021419) 1099511627776 := root129_rup_cert (1412987021419 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P02LogPositive.lo = N3.frac (1412987021417) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082P02LogPositive.hi = N3.frac (1412987021419) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412987021417 : Int) * 1099511627776 = (1412987021417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogK : Rat) * L2.lo))) = q11EdgeS002G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412987021419 : Int) * 1099511627776 = (1412987021419 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P02LogY * q11EdgeS002G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P02LogY) * q11EdgeS002G005082P02LogP6) / ((1 : Rat) - (q11EdgeS002G005082P02LogY ^ 2))))) + ((q11EdgeS002G005082P02LogUp - q11EdgeS002G005082P02LogDown) / q11EdgeS002G005082P02LogDown)) + ((q11EdgeS002G005082P02LogK : Rat) * L2.hi))) = q11EdgeS002G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P02LogValue : QI := ⟨((1412987021417 : Rat) / 1099511627776), ((1412987021419 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P02LogValue_exact : logI q11EdgeS002G005082P02LogArgument = q11EdgeS002G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P02LogArgument q11EdgeS002G005082P02LogK q11EdgeS002G005082P02LogPositive q11EdgeS002G005082P02LogValue q11EdgeS002G005082P02LogK_exact q11EdgeS002G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02LogArgument = N3.frac (145851750654479378325563005606237834090921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (145851750654479378325563005606237834090921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145851750654479378325563005606237834090920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P02LogPositive.lo = N3.frac (1412987021417) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P02LogPositive.hi = N3.frac (1412987021419) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P02LogValue.lo = N3.frac (1412987021417) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P02LogValue.hi = N3.frac (1412987021419) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412987021417 : Int) * 1099511627776 = (1412987021417 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P02LogPositive.lo = q11EdgeS002G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1412987021419 : Int) * 1099511627776 = (1412987021419 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P02LogPositive.hi = q11EdgeS002G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P02AtanMagnitude : Rat := ((380719164629009448589 : Rat) / 30077705010000000000)
def q11EdgeS002G005082P02AtanReduced : Rat := ((30077705010000000000 : Rat) / 380719164629009448589)
def q11EdgeS002G005082P02AtanRatio : Rat := ((30077705010000000000 : Rat) / 380719164629009448589)
def q11EdgeS002G005082P02AtanDown : Rat := ((43431995901 : Rat) / 549755813888)
def q11EdgeS002G005082P02AtanUp : Rat := ((86863991803 : Rat) / 1099511627776)
def q11EdgeS002G005082P02AtanIndex : Nat := 0
theorem q11EdgeS002G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P02AtanArgument = q11EdgeS002G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P02AtanArgument = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (380719164629009448589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380719164629009448589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P02AtanMagnitude = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380719164629009448589 : Int) * 30077705010000000000 = (380719164629009448589 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P02AtanArgument = q11EdgeS002G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P02AtanMagnitude = q11EdgeS002G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P02AtanMagnitude = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (380719164629009448589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350641459619009448588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (380719164629009448589 : Int) = (30077705010000000000 : Int) * 1 * (380719164629009448589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P02AtanMagnitude) = N3.frac (30077705010000000000) (380719164629009448589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P02AtanReduced = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hInt14 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 380719164629009448589 = (30077705010000000000 : Int) * 380719164629009448589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P02AtanMagnitude) = q11EdgeS002G005082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P02AtanIndex_exact : atIdx q11EdgeS002G005082P02AtanReduced = q11EdgeS002G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P02AtanReduced = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380719164629009448589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380719164629009448588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 380719164629009448589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140097524549009448588 rfl
  have hBridge13 : q11EdgeS002G005082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P02AtanIndex]
theorem q11EdgeS002G005082P02AtanRatio_exact : (q11EdgeS002G005082P02AtanReduced - (q11EdgeS002G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P02AtanReduced * ((q11EdgeS002G005082P02AtanIndex : Rat) / 4)) = q11EdgeS002G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P02AtanReduced = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 380719164629009448589) * (380719164629009448589 : Int) = (30077705010000000000 : Int) * 380719164629009448589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P02AtanReduced - ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (380719164629009448589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380719164629009448589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P02AtanReduced * ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P02AtanReduced * ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (380719164629009448589 : Int) = (30077705010000000000 : Int) * 380719164629009448589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P02AtanReduced - ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P02AtanReduced * ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (380719164629009448589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P02AtanRatio = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hInt35 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380719164629009448589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 380719164629009448589 = (30077705010000000000 : Int) * 380719164629009448589 := rfl
  have hBridge38 : ((q11EdgeS002G005082P02AtanReduced - ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P02AtanReduced * ((q11EdgeS002G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P02AtanDown_exact : rdn q11EdgeS002G005082P02AtanRatio = q11EdgeS002G005082P02AtanDown := by
  have hBridge1 : q11EdgeS002G005082P02AtanRatio = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hInt2 : 0 < (380719164629009448589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86863991802 : Int) * 380719164629009448589 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112885244144563532622 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((86863991802 : Int)+1) * 380719164629009448589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267833920484445915966 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P02AtanRatio) = N3.frac (86863991802) 1099511627776 := root129_rdn_cert (86863991802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86863991802 : Int) * 549755813888 = (43431995901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P02AtanRatio) = q11EdgeS002G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P02AtanUp_exact : rup q11EdgeS002G005082P02AtanRatio = q11EdgeS002G005082P02AtanUp := by
  have hBridge1 : q11EdgeS002G005082P02AtanRatio = N3.frac (30077705010000000000) (380719164629009448589) := rfl
  have hInt2 : 0 < (380719164629009448589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86863991803 : Int)-1) * 380719164629009448589 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112885244144563532621 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (86863991803 : Int) * 380719164629009448589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267833920484445915967 rfl
  have hBridge5 : (rup q11EdgeS002G005082P02AtanRatio) = N3.frac (86863991803) 1099511627776 := root129_rup_cert (86863991803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P02AtanUp = N3.frac (86863991803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86863991803 : Int) * 1099511627776 = (86863991803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P02AtanRatio) = q11EdgeS002G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P02AtanH0 : Rat := ((138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219 : Rat) / (55 * 2 ^ 390))
def q11EdgeS002G005082P02AtanH1 : Rat := ((457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903 : Rat) / (165 * 2 ^ 312))
def q11EdgeS002G005082P02AtanH2 : Rat := ((302329549544179632280758844599181629164875640663126177383147254707320259 : Rat) / (55 * 2 ^ 234))
def q11EdgeS002G005082P02AtanH3 : Rat := ((999929669296599037354267937844746754818086140471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G005082P02AtanH4 : Rat := ((3307568959528729903225775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P02AtanP1 : Rat := ((1886338267944480801801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082P02AtanP2 : Rat := ((3558272061111783847660181622704659844843601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082P02AtanP3 : Rat := ((6712104756632840085778853487005445081340149592856319527924125401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082P02AtanP4 : Rat := ((12661300060888702405013104609108983453276259325386361509376873185936651834828150647201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082P02AtanP5 : Rat := ((23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082P02AtanP6 : Rat := ((45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082P02AtanH6_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 6 0 = q11EdgeS002G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P02AtanH5_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 5 1 = q11EdgeS002G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1886338267944480801801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH6)) = q11EdgeS002G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 5 0 q11EdgeS002G005082P02AtanH6 q11EdgeS002G005082P02AtanH5 q11EdgeS002G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61b1f6352ed99177 : q11EdgeS002G005082P02AtanH4 = N3.frac (3307568959528729903225775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanH4_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 4 2 = q11EdgeS002G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH4 = N3.frac (3307568959528729903225775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61b1f6352ed99177
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1886338267944480801801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1886338267944480801801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH5) = N3.frac (-1886338267944480801801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1886338267944480801801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307568959528729903225775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH5)) = N3.frac (3307568959528729903225775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307568959528729903225775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307568959528729903225775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH5)) = q11EdgeS002G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 4 1 q11EdgeS002G005082P02AtanH5 q11EdgeS002G005082P02AtanH4 q11EdgeS002G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_454d79dec3dff048 : q11EdgeS002G005082P02AtanH3 = N3.frac (999929669296599037354267937844746754818086140471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanH3_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 3 3 = q11EdgeS002G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH3 = N3.frac (999929669296599037354267937844746754818086140471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_454d79dec3dff048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH4 = N3.frac (3307568959528729903225775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61b1f6352ed99177
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1886338267944480801801 : Int) * (3307568959528729903225775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-693243766913816987252197806813974456481068975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH4) = N3.frac (-693243766913816987252197806813974456481068975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-693243766913816987252197806813974456481068975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999929669296599037354267937844746754818086140471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH4)) = N3.frac (999929669296599037354267937844746754818086140471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999929669296599037354267937844746754818086140471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999929669296599037354267937844746754818086140471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH4)) = q11EdgeS002G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 3 2 q11EdgeS002G005082P02AtanH4 q11EdgeS002G005082P02AtanH3 q11EdgeS002G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_659ded99f8315def : q11EdgeS002G005082P02AtanH2 = N3.frac (302329549544179632280758844599181629164875640663126177383147254707320259) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanH2_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 2 4 = q11EdgeS002G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH2 = N3.frac (302329549544179632280758844599181629164875640663126177383147254707320259) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659ded99f8315def
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH3 = N3.frac (999929669296599037354267937844746754818086140471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_454d79dec3dff048
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1886338267944480801801 : Int) * (999929669296599037354267937844746754818086140471 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-269457942921034873274082668201498148594630822474166208800762227969753 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH3) = N3.frac (-269457942921034873274082668201498148594630822474166208800762227969753) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-269457942921034873274082668201498148594630822474166208800762227969753 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302329549544179632280758844599181629164875640663126177383147254707320259 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH3)) = N3.frac (302329549544179632280758844599181629164875640663126177383147254707320259) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302329549544179632280758844599181629164875640663126177383147254707320259 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302329549544179632280758844599181629164875640663126177383147254707320259 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH3)) = q11EdgeS002G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 2 3 q11EdgeS002G005082P02AtanH3 q11EdgeS002G005082P02AtanH2 q11EdgeS002G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8f5799ad0082dcb : q11EdgeS002G005082P02AtanH1 = N3.frac (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanH1_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 1 5 = q11EdgeS002G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH1 = N3.frac (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8f5799ad0082dcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH2 = N3.frac (302329549544179632280758844599181629164875640663126177383147254707320259) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659ded99f8315def
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1886338267944480801801 : Int) * (302329549544179632280758844599181629164875640663126177383147254707320259 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-570295798835602902854805829535447039868865596861067355367223558800481160686872962804410986459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH2) = N3.frac (-570295798835602902854805829535447039868865596861067355367223558800481160686872962804410986459) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-570295798835602902854805829535447039868865596861067355367223558800481160686872962804410986459 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH2)) = N3.frac (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH2)) = q11EdgeS002G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 1 4 q11EdgeS002G005082P02AtanH2 q11EdgeS002G005082P02AtanH1 q11EdgeS002G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1c3ca3df15aeaf9 : q11EdgeS002G005082P02AtanH0 = N3.frac (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanH0_exact : hsum (-q11EdgeS002G005082P02AtanDown ^ 2) 0 6 = q11EdgeS002G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge8 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (-1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P02AtanH0 = N3.frac (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1c3ca3df15aeaf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P02AtanH1 = N3.frac (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8f5799ad0082dcb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1886338267944480801801 : Int) * (457192577352126216805991027196258371002068202934478916477208049754153575728623874280582527905903 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-287473284826494276203360424073338350355672696856806925997499401891407667088493363813173922335791937364006574306977101 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH1) = N3.frac (-287473284826494276203360424073338350355672696856806925997499401891407667088493363813173922335791937364006574306977101) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-287473284826494276203360424073338350355672696856806925997499401891407667088493363813173922335791937364006574306977101 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH1)) = N3.frac (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P02AtanDown ^ 2)) * q11EdgeS002G005082P02AtanH1)) = q11EdgeS002G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P02AtanDown ^ 2) 0 5 q11EdgeS002G005082P02AtanH1 q11EdgeS002G005082P02AtanH0 q11EdgeS002G005082P02AtanH1_exact hBridge33
theorem q11EdgeS002G005082P02AtanP0_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d93949312814be5 : q11EdgeS002G005082P02AtanP1 = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP1_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP1 = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d93949312814be5
  have hBridge2 : q11EdgeS002G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP0 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1886338267944480801801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1886338267944480801801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP0 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 0 q11EdgeS002G005082P02AtanP0 q11EdgeS002G005082P02AtanP1 q11EdgeS002G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b510658e0745445 : q11EdgeS002G005082P02AtanP2 = N3.frac (3558272061111783847660181622704659844843601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP2_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP2 = N3.frac (3558272061111783847660181622704659844843601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b510658e0745445
  have hBridge2 : q11EdgeS002G005082P02AtanP1 = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d93949312814be5
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1886338267944480801801 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3558272061111783847660181622704659844843601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP1 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (3558272061111783847660181622704659844843601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3558272061111783847660181622704659844843601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3558272061111783847660181622704659844843601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP1 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 1 q11EdgeS002G005082P02AtanP1 q11EdgeS002G005082P02AtanP2 q11EdgeS002G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e13bd85105599619 : q11EdgeS002G005082P02AtanP3 = N3.frac (6712104756632840085778853487005445081340149592856319527924125401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP3_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP3 = N3.frac (6712104756632840085778853487005445081340149592856319527924125401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e13bd85105599619
  have hBridge2 : q11EdgeS002G005082P02AtanP2 = N3.frac (3558272061111783847660181622704659844843601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b510658e0745445
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3558272061111783847660181622704659844843601 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6712104756632840085778853487005445081340149592856319527924125401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP2 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (6712104756632840085778853487005445081340149592856319527924125401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6712104756632840085778853487005445081340149592856319527924125401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6712104756632840085778853487005445081340149592856319527924125401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP2 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 2 q11EdgeS002G005082P02AtanP2 q11EdgeS002G005082P02AtanP3 q11EdgeS002G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc507e65e5e6f3c3 : q11EdgeS002G005082P02AtanP4 = N3.frac (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP4_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP4 = N3.frac (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc507e65e5e6f3c3
  have hBridge2 : q11EdgeS002G005082P02AtanP3 = N3.frac (6712104756632840085778853487005445081340149592856319527924125401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e13bd85105599619
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6712104756632840085778853487005445081340149592856319527924125401 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP3 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP3 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 3 q11EdgeS002G005082P02AtanP3 q11EdgeS002G005082P02AtanP4 q11EdgeS002G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe7c62c997cfeb92 : q11EdgeS002G005082P02AtanP5 = N3.frac (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP5_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP5 = N3.frac (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe7c62c997cfeb92
  have hBridge2 : q11EdgeS002G005082P02AtanP4 = N3.frac (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc507e65e5e6f3c3
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12661300060888702405013104609108983453276259325386361509376873185936651834828150647201 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP4 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP4 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 4 q11EdgeS002G005082P02AtanP4 q11EdgeS002G005082P02AtanP5 q11EdgeS002G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fbf574152005a608 : q11EdgeS002G005082P02AtanP6 = N3.frac (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanP6_exact : (q11EdgeS002G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P02AtanP6 = N3.frac (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbf574152005a608
  have hBridge2 : q11EdgeS002G005082P02AtanP5 = N3.frac (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe7c62c997cfeb92
  have hBridge3 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43431995901 : Int) * (43431995901 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1886338267944480801801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P02AtanDown ^ 2) = (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanDown) := pow_two q11EdgeS002G005082P02AtanDown
  have hBridge10 : (q11EdgeS002G005082P02AtanDown ^ 2) = N3.frac (1886338267944480801801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23883494826782144207902363628745606344508355868234301503032389287924826360431850216807932280981417556409001 : Int) * (1886338267944480801801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P02AtanP5 * (q11EdgeS002G005082P02AtanDown ^ 2)) = N3.frac (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P02AtanP5 * (q11EdgeS002G005082P02AtanDown ^ 2)) = q11EdgeS002G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P02AtanDown ^ 2) 5 q11EdgeS002G005082P02AtanP5 q11EdgeS002G005082P02AtanP6 q11EdgeS002G005082P02AtanP5_exact hBridge19
def q11EdgeS002G005082P02AtanSeries : QI := ⟨((23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Rat) / (715 * 2 ^ 507)), ((23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G005082P02AtanShifted : QI := ⟨((23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Rat) / (715 * 2 ^ 507)), ((23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G005082P02AtanPositive : QI := ⟨((8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS002G005082P02AtanValue : QI := ⟨((820212438695 : Rat) / 549755813888), ((102526554837 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_6a59804749c90caa : q11EdgeS002G005082P02AtanSeries.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_083d0917561c8e12 : q11EdgeS002G005082P02AtanSeries.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanSeries_exact : atser q11EdgeS002G005082P02AtanRatio = q11EdgeS002G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P02AtanRatio q11EdgeS002G005082P02AtanDown q11EdgeS002G005082P02AtanUp q11EdgeS002G005082P02AtanH0 q11EdgeS002G005082P02AtanP6 q11EdgeS002G005082P02AtanSeries
    q11EdgeS002G005082P02AtanDown_exact q11EdgeS002G005082P02AtanUp_exact q11EdgeS002G005082P02AtanH0_exact q11EdgeS002G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02AtanDown = N3.frac (43431995901) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P02AtanUp = N3.frac (86863991803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P02AtanH0 = N3.frac (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1c3ca3df15aeaf9
  have hBridge7 : q11EdgeS002G005082P02AtanP6 = N3.frac (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbf574152005a608
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43431995901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43431995901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (43431995901 : Int) * (138407588526482072551018860728432182243525009535181565345180493381053532968581687988365043294859111118275323951573015219 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (6011317817549464004985835772530956413357263197922991661362642838631074674953008234494331496074008448461437396054166319493818617319 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) = N3.frac (6011317817549464004985835772530956413357263197922991661362642838631074674953008234494331496074008448461437396054166319493818617319) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43431995901 : Int) * (45052350264013197435487867482881450896164807147621537230759789043968691450544937157891423764148535820118169766400018410773410801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) = N3.frac (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat)) = N3.frac (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((6011317817549464004985835772530956413357263197922991661362642838631074674953008234494331496074008448461437396054166319493818617319 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) - ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat))) = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((6011317817549464004985835772530956413357263197922991661362642838631074674953008234494331496074008448461437396054166319493818617319 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1956713491997037458828012772451738362991162680655954106905678048873272915852401454857842906727553198494524022629907727143035312148821126701 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23618521288521388995832368963978514992738490061732146089458901062577884566575381654898161206350217171788016676622360893822263877525828326076682426494020523 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) + ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat))) = N3.frac (23618521288521388995832368963978514992738490061732146089458901062577884566575381654898161206350217171788016676622360893822263877525828326076682426494020523) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86863991803 : Int) * 549755813888 - (43431995901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082P02AtanUp - q11EdgeS002G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((23618521288521388995832368963978514992738490061732146089458901062577884566575381654898161206350217171788016676622360893822263877525828326076682426494020523 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) + ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P02AtanUp - q11EdgeS002G005082P02AtanDown)) = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P02AtanSeries.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a59804749c90caa
  have hBridge52 : q11EdgeS002G005082P02AtanSeries.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_083d0917561c8e12
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) - ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat))) = q11EdgeS002G005082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanH0) + ((q11EdgeS002G005082P02AtanDown * q11EdgeS002G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P02AtanUp - q11EdgeS002G005082P02AtanDown)) = q11EdgeS002G005082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ab4cacb593483da6 : q11EdgeS002G005082P02AtanShifted.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9b9fc5babfa3a5d : q11EdgeS002G005082P02AtanShifted.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanShifted_exact : atanS q11EdgeS002G005082P02AtanReduced = q11EdgeS002G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P02AtanReduced q11EdgeS002G005082P02AtanRatio q11EdgeS002G005082P02AtanIndex q11EdgeS002G005082P02AtanSeries q11EdgeS002G005082P02AtanShifted
    q11EdgeS002G005082P02AtanIndex_exact q11EdgeS002G005082P02AtanRatio_exact q11EdgeS002G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02AtanSeries.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a59804749c90caa
  have hBridge5 : q11EdgeS002G005082P02AtanSeries.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_083d0917561c8e12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P02AtanSeries.lo) = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P02AtanSeries.hi) = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P02AtanShifted.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab4cacb593483da6
  have hBridge17 : q11EdgeS002G005082P02AtanShifted.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9b9fc5babfa3a5d
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P02AtanSeries.lo) = q11EdgeS002G005082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P02AtanSeries.hi) = q11EdgeS002G005082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_71eb9ec5ed795a4d : q11EdgeS002G005082P02AtanPositive.lo = N3.frac (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69a78a251001417d : q11EdgeS002G005082P02AtanPositive.hi = N3.frac (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P02AtanPositive_exact : atanP q11EdgeS002G005082P02AtanMagnitude = q11EdgeS002G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P02AtanMagnitude q11EdgeS002G005082P02AtanReduced q11EdgeS002G005082P02AtanShifted q11EdgeS002G005082P02AtanPositive
    q11EdgeS002G005082P02AtanReduced_exact q11EdgeS002G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02AtanMagnitude = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (380719164629009448589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350641459619009448588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P02AtanShifted.lo = N3.frac (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab4cacb593483da6
  have hBridge24 : q11EdgeS002G005082P02AtanShifted.hi = N3.frac (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9b9fc5babfa3a5d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (23618521288793856062907067992962626567360330138466795463483004379577920849062215247824935183203979240109598312288776452385716726081766473368026557840944043 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P02AtanShifted.hi) = N3.frac (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (23618521288521173757348249289858043911333520370512217061564028907626124941990005594877417442190182809068276645770526496179774587675842592192346056170083413 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P02AtanShifted.lo) = N3.frac (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P02AtanPositive.lo = N3.frac (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71eb9ec5ed795a4d
  have hBridge46 : q11EdgeS002G005082P02AtanPositive.hi = N3.frac (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69a78a251001417d
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P02AtanShifted.hi) = q11EdgeS002G005082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P02AtanShifted.lo) = q11EdgeS002G005082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P02AtanValue_exact : atanI q11EdgeS002G005082P02AtanArgument = q11EdgeS002G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P02AtanArgument q11EdgeS002G005082P02AtanMagnitude q11EdgeS002G005082P02AtanPositive q11EdgeS002G005082P02AtanValue
    q11EdgeS002G005082P02AtanMagnitude_exact q11EdgeS002G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02AtanArgument = N3.frac (380719164629009448589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (380719164629009448589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380719164629009448589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P02AtanPositive.lo = N3.frac (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71eb9ec5ed795a4d
  have hBridge10 : q11EdgeS002G005082P02AtanPositive.hi = N3.frac (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69a78a251001417d
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1640424877390 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3122866073971487512325966146555234056395669375388777789316593171319360960485183219456716334062540411319862092192090254427823790434655102639050469874201678447639099604992 rfl
  have hInt13 : (8525118925075053605095471142999275011070485554985608866826899725967752651597734044007208898790754626372819217380057151535516539693349745704683320481027165305322525162817 : Int) * 1099511627776 < ((1640424877390 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2591182472526904667994909422858177549646564664945185405216007727578919470250515771611491956984875292691085122532532428120004184248714174785583068276198321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P02AtanPositive.lo) = N3.frac (1640424877390) 1099511627776 := root129_rdn_cert (1640424877390 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1640424877392 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3127379983559287033294577895418362091804690744691583017786284726893131499964457091641834267039655778796540242615615167230013014682563196701607413067740431907781601132543 rfl
  have hInt17 : (8525118925080254607351039117953457772753851288575217779752110886097702266212979172314328431685815652132628826998560411166066693140743074746536239454306313137453017072319 : Int) * 1099511627776 ≤ (1640424877392 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2586668562939105147026297673995049514237543295642380176746316172005148930771241899426374024007759925214406972109007515317814960000806080723026125082659568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS002G005082P02AtanPositive.hi) = N3.frac (1640424877392) 1099511627776 := root129_rup_cert (1640424877392 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P02AtanValue.lo = N3.frac (820212438695) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G005082P02AtanValue.hi = N3.frac (102526554837) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640424877390 : Int) * 549755813888 = (820212438695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P02AtanPositive.lo) = q11EdgeS002G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640424877392 : Int) * 68719476736 = (102526554837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P02AtanPositive.hi) = q11EdgeS002G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P02 : EV := ⟨⟨((-249646610441 : Rat) / 549755813888), ((-499293220879 : Rat) / 1099511627776)⟩, ⟨((1412987021417 : Rat) / 2199023255552), ((1412987021419 : Rat) / 2199023255552)⟩, ⟨((820212438695 : Rat) / 549755813888), ((102526554837 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G005082P02AtU_exact : edge q11EdgeS002G005082P02U q11EdgeS002G005082Y = q11EdgeS002G005082P02 := by
  refine q11Edge082_exact q11EdgeS002G005082P02U q11EdgeS002G005082Y q11EdgeS002G005082P02LogArgument q11EdgeS002G005082P02AtanArgument q11EdgeS002G005082P02LogValue q11EdgeS002G005082P02AtanValue q11EdgeS002G005082P02
    q11EdgeS002G005082P02LogArgument_exact q11EdgeS002G005082P02AtanArgument_exact q11EdgeS002G005082P02LogValue_exact q11EdgeS002G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P02U = N3.frac (380719164629009448589) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (380719164629009448589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380719164629009448589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P02LogValue.lo = N3.frac (1412987021417) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P02LogValue.hi = N3.frac (1412987021419) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1412987021417 : Int) * (2199023255552 : Int) = (1412987021417 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) = N3.frac (1412987021417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1412987021419 : Int) * (2199023255552 : Int) = (1412987021419 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) = N3.frac (1412987021419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P02AtanValue.lo = N3.frac (820212438695) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G005082P02AtanValue.hi = N3.frac (102526554837) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1412987021417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786036234135 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-786036234135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380719164629009448589 : Int) * (-786036234135 : Int) * (88340287350146550619147599872000 : Int) = (-59851811685601936268846089877103 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-59851811685601936268846089877103) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13272278748519613975232512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (820212438695 : Int) * (13272278748519613975232512 : Int) = (2965157184687610500234375 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.lo) = N3.frac (2965157184687610500234375) (13272278748519613975232512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13272278748519613975232512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88340287350146550619147599872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-59851811685601936268846089877103 : Int) * 13272278748519613975232512 + (2965157184687610500234375 : Int) * 88340287350146550619147599872000) * (88340287350146550619147599872000 : Int) = (-40115725464321200779286089877103 : Int) * 88340287350146550619147599872000 * 13272278748519613975232512 := rfl
  have hBridge57 : ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.lo)) = N3.frac (-40115725464321200779286089877103) (88340287350146550619147599872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1412987021419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786036234133 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-786036234133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380719164629009448589 : Int) * (-786036234133 : Int) * (441701436750732753095737999360000 : Int) = (-299259058427248243014972430488337 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-299259058427248243014972430488337) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (102526554837 : Int) * (21567452966344372709752832 : Int) = (4818380425123241614640625 : Int) * 40172511649028161 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.hi) = N3.frac (4818380425123241614640625) (21567452966344372709752832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21567452966344372709752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-299259058427248243014972430488337 : Int) * 21567452966344372709752832 + (4818380425123241614640625 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (-200578627320724254747132430488337 : Int) * 441701436750732753095737999360000 * 21567452966344372709752832 := rfl
  have hBridge77 : ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.hi)) = N3.frac (-200578627320724254747132430488337) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88340287350146550619147599872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-499293220882 : Int) * 88340287350146550619147599872000 ≤ (-40115725464321200779286089877103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5135293616688057482895605891072 rfl
  have hInt80 : (-40115725464321200779286089877103 : Int) * 1099511627776 < ((-499293220882 : Int)+1) * 88340287350146550619147599872000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83204993733458493136251993980927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.lo))) = N3.frac (-499293220882) 1099511627776 := root129_rdn_cert (-499293220882 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-499293220879 : Int)-1) * 441701436750732753095737999360000 < (-200578627320724254747132430488337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111767037016742786591193183551487 rfl
  have hInt84 : (-200578627320724254747132430488337 : Int) * 1099511627776 ≤ (-499293220879 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329934399733989966504544815808512 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.hi))) = N3.frac (-499293220879) 1099511627776 := root129_rup_cert (-499293220879 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P02.g.lo = N3.frac (-249646610441) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-499293220882 : Int) * 549755813888 = (-249646610441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.lo))) = q11EdgeS002G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P02.g.hi = N3.frac (-499293220879) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-499293220879 : Int) * 1099511627776 = (-499293220879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P02AtanValue.hi))) = q11EdgeS002G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P02.l.lo = N3.frac (1412987021417) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412987021417 : Int) * 2199023255552 = (1412987021417 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.lo) = q11EdgeS002G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P02.l.hi = N3.frac (1412987021419) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1412987021419 : Int) * 2199023255552 = (1412987021419 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P02LogValue.hi) = q11EdgeS002G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P02.a.lo = N3.frac (820212438695) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820212438695 : Int) * 549755813888 = (820212438695 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G005082P02AtanValue.lo = q11EdgeS002G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P02.a.hi = N3.frac (102526554837) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102526554837 : Int) * 68719476736 = (102526554837 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G005082P02AtanValue.hi = q11EdgeS002G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P02_exact : edge (q11EdgeS002G005082X - pinnedEdge 2) q11EdgeS002G005082Y = q11EdgeS002G005082P02 := by
  rw [q11EdgeS002G005082P02U_exact]
  exact q11EdgeS002G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
