/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082F02U : Rat := ((24532762040587241299421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082F02LogArgument : Rat := ((601864916653218854615578917901425664574935241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082F02AtanArgument : Rat := ((24532762040587241299421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082F02U_exact : q11EdgeS000G010082X + frequencyEdge 2 = q11EdgeS000G010082F02U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 2 + (5 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (24532762040587241299421 : Int) * 5000324300190331645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G010082X + frequencyEdge 2) = N3.frac (24532762040587241299421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082F02U = N3.frac (24532762040587241299421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24532762040587241299421 : Int) * 5000324300190331645000 = (24532762040587241299421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X + frequencyEdge 2) = q11EdgeS000G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082F02LogArgument_exact : q11EdgeS000G010082F02U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082F02LogArgument := by
  have hBridge1 : q11EdgeS000G010082F02U = N3.frac (24532762040587241299421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24532762040587241299421 : Int) * (24532762040587241299421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (601856413340078263717856417901425664574935241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082F02U * q11EdgeS000G010082F02U) = N3.frac (601856413340078263717856417901425664574935241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02U ^ 2) = (q11EdgeS000G010082F02U * q11EdgeS000G010082F02U) := pow_two q11EdgeS000G010082F02U
  have hBridge8 : (q11EdgeS000G010082F02U ^ 2) = N3.frac (601856413340078263717856417901425664574935241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((601856413340078263717856417901425664574935241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082F02U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082F02LogArgument = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 = (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082F02U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082F02AtanArgument_exact : q11EdgeS000G010082F02U / q11EdgeS000G010082Y = q11EdgeS000G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G010082F02U = N3.frac (24532762040587241299421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24532762040587241299421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (24532762040587241299421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082F02U / q11EdgeS000G010082Y) = N3.frac (24532762040587241299421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082F02AtanArgument = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24532762040587241299421 : Int) * 92213410850000000000 = (24532762040587241299421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082F02U / q11EdgeS000G010082Y) = q11EdgeS000G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082F02LogK : Int := 5
def q11EdgeS000G010082F02LogDown : Rat := ((206772387291 : Rat) / 274877906944)
def q11EdgeS000G010082F02LogUp : Rat := ((827089549165 : Rat) / 1099511627776)
def q11EdgeS000G010082F02LogY : Rat := ((-68105519653 : Rat) / 481650294235)
theorem q11EdgeS000G010082F02LogK_exact : logRed q11EdgeS000G010082F02LogArgument = q11EdgeS000G010082F02LogK := by
  have hBridge1 : q11EdgeS000G010082F02LogArgument = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6041503712060951897372495458774495636541639 : Int) * 601864916653218854615578917901425664574935241 + (145427899594790180175765844608867636624664865 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082F02LogArgument.num = (601864916653218854615578917901425664574935241 : Int) ∧ q11EdgeS000G010082F02LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-6041503712060951897372495458774495636541639) (145427899594790180175765844608867636624664865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601864916653218854615578917901425664574935241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601864916653218854615578917901425664574935241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601864916653218854615578917901425664574935241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400051889713182878386258770161414496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601864916653218854615578917901425664574935241 : Int) * 1 * (400051889713182878386258770161414496400000000 : Int) = (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082F02LogArgument / pow2z (4 : Int)) = N3.frac (601864916653218854615578917901425664574935241) (400051889713182878386258770161414496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400051889713182878386258770161414496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400051889713182878386258770161414496399999999 rfl
  have hInt41 : (4 : Int) * 400051889713182878386258770161414496400000000 < (601864916653218854615578917901425664574935241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205387191106925050301701673058619008124805722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601864916653218854615578917901425664574935241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G010082F02LogDown_exact : rdn (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK) = q11EdgeS000G010082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogArgument = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800103779426365756772517540322828992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601864916653218854615578917901425664574935241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK) = N3.frac (601864916653218854615578917901425664574935241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800103779426365756772517540322828992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827089549164 : Int) * 800103779426365756772517540322828992800000000 ≤ (601864916653218854615578917901425664574935241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481880644400254619494375695829423942496854016 rfl
  have hInt18 : (601864916653218854615578917901425664574935241 : Int) * 1099511627776 < ((827089549164 : Int)+1) * 800103779426365756772517540322828992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318223135026111137278141844493405050303145983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK)) = N3.frac (827089549164) 1099511627776 := root129_rdn_cert (827089549164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F02LogDown = N3.frac (206772387291) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827089549164 : Int) * 274877906944 = (206772387291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK)) = q11EdgeS000G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F02LogUp_exact : rup (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK) = q11EdgeS000G010082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogArgument = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800103779426365756772517540322828992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601864916653218854615578917901425664574935241 : Int) * 1 * (800103779426365756772517540322828992800000000 : Int) = (601864916653218854615578917901425664574935241 : Int) * 25003243107073929899141173135088406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK) = N3.frac (601864916653218854615578917901425664574935241) (800103779426365756772517540322828992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800103779426365756772517540322828992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827089549165 : Int)-1) * 800103779426365756772517540322828992800000000 < (601864916653218854615578917901425664574935241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481880644400254619494375695829423942496854015 rfl
  have hInt18 : (601864916653218854615578917901425664574935241 : Int) * 1099511627776 ≤ (827089549165 : Int) * 800103779426365756772517540322828992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318223135026111137278141844493405050303145984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK)) = N3.frac (827089549165) 1099511627776 := root129_rup_cert (827089549165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F02LogUp = N3.frac (827089549165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827089549165 : Int) * 1099511627776 = (827089549165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082F02LogArgument / pow2z q11EdgeS000G010082F02LogK)) = q11EdgeS000G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F02LogY_exact : logCoordinate q11EdgeS000G010082F02LogDown = q11EdgeS000G010082F02LogY := by
  have hBridge1 : q11EdgeS000G010082F02LogDown = N3.frac (206772387291) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206772387291 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68105519653 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082F02LogDown - (1 : Rat)) = N3.frac (-68105519653) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206772387291 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481650294235 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082F02LogDown + (1 : Rat)) = N3.frac (481650294235) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68105519653 : Int) * 274877906944 * (481650294235 : Int) = (-68105519653 : Int) * 274877906944 * (481650294235 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082F02LogDown - (1 : Rat)) / (q11EdgeS000G010082F02LogDown + (1 : Rat))) = N3.frac (-68105519653) (481650294235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082F02LogDown = ((q11EdgeS000G010082F02LogDown - (1 : Rat)) / (q11EdgeS000G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082F02LogDown = N3.frac (-68105519653) (481650294235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt23 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68105519653 : Int) * 481650294235 = (-68105519653 : Int) * 481650294235 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082F02LogDown = q11EdgeS000G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082F02LogH0 : Rat := ((468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412 : Rat) / 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125)
def q11EdgeS000G010082F02LogH1 : Rat := ((677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343 : Rat) / 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125)
def q11EdgeS000G010082F02LogH2 : Rat := ((1755534387156029813424434620162968552510278982644938790138729905874800352 : Rat) / 8652153468502535712559173276288722495835613305132603943846364194621828125)
def q11EdgeS000G010082F02LogH3 : Rat := ((5412189583082313459315155199977681651653646901503 : Rat) / 37295853849955620941293411394328715096661144833125)
def q11EdgeS000G010082F02LogH4 : Rat := ((2593602321568129339751156 : Rat) / 22966713587729545349287275)
def q11EdgeS000G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F02LogP1 : Rat := ((4638361807205169240409 : Rat) / 231987005936662074235225)
def q11EdgeS000G010082F02LogP2 : Rat := ((21514400254539603586410707735336006038487281 : Rat) / 53817970923456884475170867812884148768630800625)
def q11EdgeS000G010082F02LogP3 : Rat := ((99791572445581668802206737697253851821603765212981039662177737929 : Rat) / 12485069940119099152322039359723986285477075476381823872794176327015625)
def q11EdgeS000G010082F02LogP4 : Rat := ((462869418312533759589358854929332764309291760634774360469119100069536986160642798772961 : Rat) / 2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625)
def q11EdgeS000G010082F02LogP5 : Rat := ((2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049 : Rat) / 671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625)
def q11EdgeS000G010082F02LogP6 : Rat := ((9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041 : Rat) / 155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625)
theorem q11EdgeS000G010082F02LogH6_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 6 0 = q11EdgeS000G010082F02LogH6 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082F02LogH5_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 5 1 = q11EdgeS000G010082F02LogH5 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231987005936662074235225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH6)) = q11EdgeS000G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 5 0 q11EdgeS000G010082F02LogH6 q11EdgeS000G010082F02LogH5 q11EdgeS000G010082F02LogH6_exact hBridge32
theorem q11EdgeS000G010082F02LogH4_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 4 2 = q11EdgeS000G010082F02LogH4 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH4 = N3.frac (2593602321568129339751156) (22966713587729545349287275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551857065303282816587475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (1 : Int) * (2551857065303282816587475 : Int) = (4638361807205169240409 : Int) * 231987005936662074235225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH5) = N3.frac (4638361807205169240409) (2551857065303282816587475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551857065303282816587475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22966713587729545349287275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551857065303282816587475 + (4638361807205169240409 : Int) * 9) * (22966713587729545349287275 : Int) = (2593602321568129339751156 : Int) * 9 * 2551857065303282816587475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH5)) = N3.frac (2593602321568129339751156) (22966713587729545349287275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22966713587729545349287275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22966713587729545349287275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2593602321568129339751156 : Int) * 22966713587729545349287275 = (2593602321568129339751156 : Int) * 22966713587729545349287275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH5)) = q11EdgeS000G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 4 1 q11EdgeS000G010082F02LogH5 q11EdgeS000G010082F02LogH4 q11EdgeS000G010082F02LogH5_exact hBridge32
theorem q11EdgeS000G010082F02LogH3_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 3 3 = q11EdgeS000G010082F02LogH3 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH3 = N3.frac (5412189583082313459315155199977681651653646901503) (37295853849955620941293411394328715096661144833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH4 = N3.frac (2593602321568129339751156) (22966713587729545349287275) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22966713587729545349287275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5327979121422231563041915913475530728094449261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (2593602321568129339751156 : Int) * (5327979121422231563041915913475530728094449261875 : Int) = (12030065951440270896177040928878703365599662804 : Int) * 231987005936662074235225 * 22966713587729545349287275 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH4) = N3.frac (12030065951440270896177040928878703365599662804) (5327979121422231563041915913475530728094449261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5327979121422231563041915913475530728094449261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37295853849955620941293411394328715096661144833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5327979121422231563041915913475530728094449261875 + (12030065951440270896177040928878703365599662804 : Int) * 7) * (37295853849955620941293411394328715096661144833125 : Int) = (5412189583082313459315155199977681651653646901503 : Int) * 7 * 5327979121422231563041915913475530728094449261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH4)) = N3.frac (5412189583082313459315155199977681651653646901503) (37295853849955620941293411394328715096661144833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37295853849955620941293411394328715096661144833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37295853849955620941293411394328715096661144833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5412189583082313459315155199977681651653646901503 : Int) * 37295853849955620941293411394328715096661144833125 = (5412189583082313459315155199977681651653646901503 : Int) * 37295853849955620941293411394328715096661144833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH4)) = q11EdgeS000G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 3 2 q11EdgeS000G010082F02LogH4 q11EdgeS000G010082F02LogH3 q11EdgeS000G010082F02LogH4_exact hBridge32
theorem q11EdgeS000G010082F02LogH2_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 2 4 = q11EdgeS000G010082F02LogH2 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH2 = N3.frac (1755534387156029813424434620162968552510278982644938790138729905874800352) (8652153468502535712559173276288722495835613305132603943846364194621828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH3 = N3.frac (5412189583082313459315155199977681651653646901503) (37295853849955620941293411394328715096661144833125) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37295853849955620941293411394328715096661144833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (5412189583082313459315155199977681651653646901503 : Int) * (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) = (25103693455522670912599964905224053343156321618418001369457066950434727 : Int) * 231987005936662074235225 * 37295853849955620941293411394328715096661144833125 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH3) = N3.frac (25103693455522670912599964905224053343156321618418001369457066950434727) (8652153468502535712559173276288722495835613305132603943846364194621828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8652153468502535712559173276288722495835613305132603943846364194621828125 + (25103693455522670912599964905224053343156321618418001369457066950434727 : Int) * 5) * (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) = (1755534387156029813424434620162968552510278982644938790138729905874800352 : Int) * 5 * 8652153468502535712559173276288722495835613305132603943846364194621828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH3)) = N3.frac (1755534387156029813424434620162968552510278982644938790138729905874800352) (8652153468502535712559173276288722495835613305132603943846364194621828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1755534387156029813424434620162968552510278982644938790138729905874800352 : Int) * 8652153468502535712559173276288722495835613305132603943846364194621828125 = (1755534387156029813424434620162968552510278982644938790138729905874800352 : Int) * 8652153468502535712559173276288722495835613305132603943846364194621828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH3)) = q11EdgeS000G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 2 3 q11EdgeS000G010082F02LogH3 q11EdgeS000G010082F02LogH2 q11EdgeS000G010082F02LogH3_exact hBridge32
theorem q11EdgeS000G010082F02LogH1_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 1 5 = q11EdgeS000G010082F02LogH1 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH1 = N3.frac (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343) (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH2 = N3.frac (1755534387156029813424434620162968552510278982644938790138729905874800352) (8652153468502535712559173276288722495835613305132603943846364194621828125) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8652153468502535712559173276288722495835613305132603943846364194621828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (1755534387156029813424434620162968552510278982644938790138729905874800352 : Int) * (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) = (8142803652619861693065915385316914691844870701724188095066212412219441550987300918874365823968 : Int) * 231987005936662074235225 * 8652153468502535712559173276288722495835613305132603943846364194621828125 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH2) = N3.frac (8142803652619861693065915385316914691844870701724188095066212412219441550987300918874365823968) (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 + (8142803652619861693065915385316914691844870701724188095066212412219441550987300918874365823968 : Int) * 3) * (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) = (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343 : Int) * 3 * 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH2)) = N3.frac (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343) (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343 : Int) * 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 = (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343 : Int) * 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH2)) = q11EdgeS000G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 1 4 q11EdgeS000G010082F02LogH2 q11EdgeS000G010082F02LogH1 q11EdgeS000G010082F02LogH2_exact hBridge32
theorem q11EdgeS000G010082F02LogH0_exact : hsum (q11EdgeS000G010082F02LogY ^ 2) 0 6 = q11EdgeS000G010082F02LogH0 := by
  have hBridge1 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt2 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge6 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge8 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F02LogH0 = N3.frac (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412) (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F02LogH1 = N3.frac (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343) (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125) := rfl
  have hInt19 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4638361807205169240409 : Int) * (677205196340089564783474271403820347613754961591964383866578880549915041860519907556857956058343 : Int) * (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) = (3141122718344749295985043168088285387081021132525531957421104765331628770584549373722906931864365880728999532997182287 : Int) * 231987005936662074235225 * 2007187178062409109271225068055510298765730272670720587314538004413086800928597819913950770703125 := rfl
  have hBridge23 : ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH1) = N3.frac (3141122718344749295985043168088285387081021132525531957421104765331628770584549373722906931864365880728999532997182287) (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 + (3141122718344749295985043168088285387081021132525531957421104765331628770584549373722906931864365880728999532997182287 : Int) * 1) * (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) = (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412 : Int) * 1 * 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH1)) = N3.frac (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412) (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412 : Int) * 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 = (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412 : Int) * 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F02LogY ^ 2) * q11EdgeS000G010082F02LogH1)) = q11EdgeS000G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 0 5 q11EdgeS000G010082F02LogH1 q11EdgeS000G010082F02LogH0 q11EdgeS000G010082F02LogH1_exact hBridge32
theorem q11EdgeS000G010082F02LogP0_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F02LogP0 := by
  have hBridge1 : q11EdgeS000G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082F02LogP1_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F02LogP1 := by
  have hBridge1 : q11EdgeS000G010082F02LogP1 = N3.frac (4638361807205169240409) (231987005936662074235225) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4638361807205169240409 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 1 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP0 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4638361807205169240409 : Int) * 231987005936662074235225 = (4638361807205169240409 : Int) * 231987005936662074235225 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP0 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 0 q11EdgeS000G010082F02LogP0 q11EdgeS000G010082F02LogP1 q11EdgeS000G010082F02LogP0_exact hBridge19
theorem q11EdgeS000G010082F02LogP2_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F02LogP2 := by
  have hBridge1 : q11EdgeS000G010082F02LogP2 = N3.frac (21514400254539603586410707735336006038487281) (53817970923456884475170867812884148768630800625) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP1 = N3.frac (4638361807205169240409) (231987005936662074235225) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53817970923456884475170867812884148768630800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4638361807205169240409 : Int) * (4638361807205169240409 : Int) * (53817970923456884475170867812884148768630800625 : Int) = (21514400254539603586410707735336006038487281 : Int) * 231987005936662074235225 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP1 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (21514400254539603586410707735336006038487281) (53817970923456884475170867812884148768630800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53817970923456884475170867812884148768630800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53817970923456884475170867812884148768630800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21514400254539603586410707735336006038487281 : Int) * 53817970923456884475170867812884148768630800625 = (21514400254539603586410707735336006038487281 : Int) * 53817970923456884475170867812884148768630800625 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP1 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 1 q11EdgeS000G010082F02LogP1 q11EdgeS000G010082F02LogP2 q11EdgeS000G010082F02LogP1_exact hBridge19
theorem q11EdgeS000G010082F02LogP3_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F02LogP3 := by
  have hBridge1 : q11EdgeS000G010082F02LogP3 = N3.frac (99791572445581668802206737697253851821603765212981039662177737929) (12485069940119099152322039359723986285477075476381823872794176327015625) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP2 = N3.frac (21514400254539603586410707735336006038487281) (53817970923456884475170867812884148768630800625) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (53817970923456884475170867812884148768630800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12485069940119099152322039359723986285477075476381823872794176327015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21514400254539603586410707735336006038487281 : Int) * (4638361807205169240409 : Int) * (12485069940119099152322039359723986285477075476381823872794176327015625 : Int) = (99791572445581668802206737697253851821603765212981039662177737929 : Int) * 53817970923456884475170867812884148768630800625 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP2 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (99791572445581668802206737697253851821603765212981039662177737929) (12485069940119099152322039359723986285477075476381823872794176327015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12485069940119099152322039359723986285477075476381823872794176327015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12485069940119099152322039359723986285477075476381823872794176327015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99791572445581668802206737697253851821603765212981039662177737929 : Int) * 12485069940119099152322039359723986285477075476381823872794176327015625 = (99791572445581668802206737697253851821603765212981039662177737929 : Int) * 12485069940119099152322039359723986285477075476381823872794176327015625 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP2 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 2 q11EdgeS000G010082F02LogP2 q11EdgeS000G010082F02LogP3 q11EdgeS000G010082F02LogP2_exact hBridge19
theorem q11EdgeS000G010082F02LogP4_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F02LogP4 := by
  have hBridge1 : q11EdgeS000G010082F02LogP4 = N3.frac (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961) (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP3 = N3.frac (99791572445581668802206737697253851821603765212981039662177737929) (12485069940119099152322039359723986285477075476381823872794176327015625) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (12485069940119099152322039359723986285477075476381823872794176327015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99791572445581668802206737697253851821603765212981039662177737929 : Int) * (4638361807205169240409 : Int) * (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 : Int) = (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961 : Int) * 12485069940119099152322039359723986285477075476381823872794176327015625 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP3 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961) (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961 : Int) * 2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 = (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961 : Int) * 2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP3 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 3 q11EdgeS000G010082F02LogP3 q11EdgeS000G010082F02LogP4 q11EdgeS000G010082F02LogP3_exact hBridge19
theorem q11EdgeS000G010082F02LogP5_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F02LogP5 := by
  have hBridge1 : q11EdgeS000G010082F02LogP5 = N3.frac (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049) (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP4 = N3.frac (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961) (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462869418312533759589358854929332764309291760634774360469119100069536986160642798772961 : Int) * (4638361807205169240409 : Int) * (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 : Int) = (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049 : Int) * 2896373994318050662729040502244603605722554506018355825850704191072275326015292669428500390625 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP4 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049) (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049 : Int) * 671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 = (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049 : Int) * 671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP4 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 4 q11EdgeS000G010082F02LogP4 q11EdgeS000G010082F02LogP5 q11EdgeS000G010082F02LogP4_exact hBridge19
theorem q11EdgeS000G010082F02LogP6_exact : (q11EdgeS000G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F02LogP6 := by
  have hBridge1 : q11EdgeS000G010082F02LogP6 = N3.frac (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041) (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625) := rfl
  have hBridge2 : q11EdgeS000G010082F02LogP5 = N3.frac (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049) (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625) := rfl
  have hBridge3 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hInt4 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge8 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge10 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge9.trans hBridge8
  have hInt11 : (671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2146955831624129546841140342340588553991120866374657085733011539905309323444033686928998994975951245617781049 : Int) * (4638361807205169240409 : Int) * (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 : Int) = (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041 : Int) * 671921131014655263963684354841742411906646901584905898404692976017276042523667914688659018288266616883941660634765625 * 231987005936662074235225 := rfl
  have hBridge15 : (q11EdgeS000G010082F02LogP5 * (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041) (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041 : Int) * 155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 = (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041 : Int) * 155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 := rfl
  have hBridge19 : (q11EdgeS000G010082F02LogP5 * (q11EdgeS000G010082F02LogY ^ 2)) = q11EdgeS000G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02LogY ^ 2) 5 q11EdgeS000G010082F02LogP5 q11EdgeS000G010082F02LogP6 q11EdgeS000G010082F02LogP5_exact hBridge19
def q11EdgeS000G010082F02LogPositive : QI := ⟨((1748788355903 : Rat) / 549755813888), ((3497576711849 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082F02LogPositive_exact : logPos q11EdgeS000G010082F02LogArgument q11EdgeS000G010082F02LogK = q11EdgeS000G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082F02LogArgument q11EdgeS000G010082F02LogK q11EdgeS000G010082F02LogDown q11EdgeS000G010082F02LogUp q11EdgeS000G010082F02LogY q11EdgeS000G010082F02LogH0 q11EdgeS000G010082F02LogP6 q11EdgeS000G010082F02LogPositive
    q11EdgeS000G010082F02LogDown_exact q11EdgeS000G010082F02LogUp_exact q11EdgeS000G010082F02LogY_exact q11EdgeS000G010082F02LogH0_exact q11EdgeS000G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02LogDown = N3.frac (206772387291) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G010082F02LogUp = N3.frac (827089549165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F02LogY = N3.frac (-68105519653) (481650294235) := rfl
  have hBridge7 : q11EdgeS000G010082F02LogH0 = N3.frac (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412) (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125) := rfl
  have hBridge8 : q11EdgeS000G010082F02LogP6 = N3.frac (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041) (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206772387291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206772387290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481650294235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481650294234 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68105519653 : Int) * 1 < (0 : Int) * 481650294235 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68105519652 rfl
  have hBridge16 : q11EdgeS000G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082F02LogY) = N3.frac (68105519653) (481650294235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68105519653) (481650294235))
  have hInt18 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68105519653 : Int) * (468782466511500847222818301073415776838387323930865319551873337145303926239486414252963606605633131381300570352889760412 : Int) * (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) = (-31926673485980835301059802273803589185307050094799625234036234715916191465161404370531712223173707849797097030868842723081927377036 : Int) * 481650294235 * 465641343793156097926833257905327491451306302798339787594452232379972297468901864879240699673768765500571570819892578125 := rfl
  have hBridge22 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0) = N3.frac (-31926673485980835301059802273803589185307050094799625234036234715916191465161404370531712223173707849797097030868842723081927377036) (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31926673485980835301059802273803589185307050094799625234036234715916191465161404370531712223173707849797097030868842723081927377036 : Int) * (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) = (-63853346971961670602119604547607178370614100189599250468072469431832382930322808741063424446347415699594194061737685446163854754072 : Int) * 1 * 224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) = N3.frac (-63853346971961670602119604547607178370614100189599250468072469431832382930322808741063424446347415699594194061737685446163854754072) (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75078189143926083365670428569404151028830886880434147173397252083347988431111953458742922089032872425380386860771546446949051537593463458932772216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68105519653 : Int) * (9958357931161774566854158420160701084163157218505317932670523709674734731002219261150062146408067576881532062055613070767405209041 : Int) * (75078189143926083365670428569404151028830886880434147173397252083347988431111953458742922089032872425380386860771546446949051537593463458932772216796875 : Int) = (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 481650294235 * 155876971409665526093084934227257404072975395969103112642671864770667201565136304247612253281099404673719615257719404322392028939218994140625 := rfl
  have hBridge32 : ((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) = N3.frac (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773) (75078189143926083365670428569404151028830886880434147173397252083347988431111953458742922089032872425380386860771546446949051537593463458932772216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481650294235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68105519653 : Int) * (-68105519653 : Int) * (231987005936662074235225 : Int) = (4638361807205169240409 : Int) * 481650294235 * 481650294235 := rfl
  have hBridge37 : (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) = N3.frac (4638361807205169240409) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082F02LogY ^ 2) = (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogY) := pow_two q11EdgeS000G010082F02LogY
  have hBridge39 : (q11EdgeS000G010082F02LogY ^ 2) = N3.frac (4638361807205169240409) (231987005936662074235225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231987005936662074235225 - (4638361807205169240409 : Int) * 1) * (231987005936662074235225 : Int) = (227348644129456904994816 : Int) * 1 * 231987005936662074235225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2)) = N3.frac (227348644129456904994816) (231987005936662074235225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (75078189143926083365670428569404151028830886880434147173397252083347988431111953458742922089032872425380386860771546446949051537593463458932772216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231987005936662074235225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73577071425400114765633612333873237823485228270217388121400957599988871226476468132928574705956381653335540747958978604173291754045830699417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227348644129456904994816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 231987005936662074235225 * (73577071425400114765633612333873237823485228270217388121400957599988871226476468132928574705956381653335540747958978604173291754045830699417600000000000 : Int) = (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 75078189143926083365670428569404151028830886880434147173397252083347988431111953458742922089032872425380386860771546446949051537593463458932772216796875 * (227348644129456904994816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))) = N3.frac (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773) (73577071425400114765633612333873237823485228270217388121400957599988871226476468132928574705956381653335540747958978604173291754045830699417600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73577071425400114765633612333873237823485228270217388121400957599988871226476468132928574705956381653335540747958978604173291754045830699417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * (36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 : Int) = (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 1 * 73577071425400114765633612333873237823485228270217388121400957599988871226476468132928574705956381653335540747958978604173291754045830699417600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2)))) = N3.frac (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773) (36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G010082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827089549165 : Int) * 274877906944 - (206772387291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827089549164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206772387291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (827089549164 : Int) = (1 : Int) * 1099511627776 * (206772387291 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) / q11EdgeS000G010082F02LogDown) = N3.frac (1) (827089549164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63853346971961670602119604547607178370614100189599250468072469431832382930322808741063424446347415699594194061737685446163854754072 : Int) * 36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 - (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375) * (566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000 : Int) = (-161299687312702891493789022144521235991514258055265846973506461391106136282817694742458311490038915501271609539577706252688545596169646277464629031420157 : Int) * 224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 * 36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) = N3.frac (-161299687312702891493789022144521235991514258055265846973506461391106136282817694742458311490038915501271609539577706252688545596169646277464629031420157) (566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-161299687312702891493789022144521235991514258055265846973506461391106136282817694742458311490038915501271609539577706252688545596169646277464629031420157 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000) * (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Int) = (17599514528942271850163735313231607614241284142975472070100497601240143267425169976524447893781636650865329231729850276067253255020724974951182919377333855637483 : Int) * 566543449975580883695378814970823931240836257680673888534787373519914308443868804623550025235864138730683663759284135252134346506152896385515520000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogK : Rat) * L2.lo)) = N3.frac (17599514528942271850163735313231607614241284142975472070100497601240143267425169976524447893781636650865329231729850276067253255020724974951182919377333855637483) (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63853346971961670602119604547607178370614100189599250468072469431832382930322808741063424446347415699594194061737685446163854754072 : Int) * 36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 + (678219141792346658885241448669030059105732311003442745748505683283055112459833312276870696894366009715057270305078171570113195256156398782773 : Int) * 224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375) * (944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000 : Int) = (-268832812153022903210974575084759665620846887058015486324334041370086935396165995464492409119852163394875227400589903878820229853016933105958353248184581 : Int) * 224276290245954425545743712171884626031556127917930362564375320579466251397045528981426495741257994414703014146077400444998974609375 * 36788535712700057382816806166936618911742614135108694060700478799994435613238234066464287352978190826667770373979489302086645877022915349708800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) = N3.frac (-268832812153022903210974575084759665620846887058015486324334041370086935396165995464492409119852163394875227400589903878820229853016933105958353248184581) (944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827089549164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-268832812153022903210974575084759665620846887058015486324334041370086935396165995464492409119852163394875227400589903878820229853016933105958353248184581 : Int) * 827089549164 + (1 : Int) * 944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000) * (2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000 : Int) = (-806498436455643787564036336617744112610893082153634996454261133961925109489623947926326916753340500884584486241201889032691701820042918632716659744553743 : Int) * 944239083292634806158964691618039885401393762801123147557978955866523847406448007705916708726440231217806106265473558753557244176921493975859200000000000 * 827089549164 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) / q11EdgeS000G010082F02LogDown)) = N3.frac (-806498436455643787564036336617744112610893082153634996454261133961925109489623947926326916753340500884584486241201889032691701820042918632716659744553743) (2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-806498436455643787564036336617744112610893082153634996454261133961925109489623947926326916753340500884584486241201889032691701820042918632716659744553743 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000) * (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Int) = (17599514529152956752349423517048505249864453436914856516769036818887843304803752418172812148484665550742989997525911302823148016260544147091631833586710543937557 : Int) * 2832717249877904418476894074854119656204181288403369442673936867599571542219344023117750126179320693653418318796420676260671732530764481927577600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) / q11EdgeS000G010082F02LogDown)) + ((q11EdgeS000G010082F02LogK : Rat) * L2.hi)) = N3.frac (17599514529152956752349423517048505249864453436914856516769036818887843304803752418172812148484665550742989997525911302823148016260544147091631833586710543937557) (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497576711806 : Int) * 5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 ≤ (17599514528942271850163735313231607614241284142975472070100497601240143267425169976524447893781636650865329231729850276067253255020724974951182919377333855637483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241312559083018570939805781868218899886194887974595892943797956967846883598678964413020057713876041853981424907895081516372301395131964071319970963127489527808 rfl
  have hInt115 : (17599514528942271850163735313231607614241284142975472070100497601240143267425169976524447893781636650865329231729850276067253255020724974951182919377333855637483 : Int) * 1099511627776 < ((3497576711806 : Int)+1) * 5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291338319584763496397877958081233553637596690938235049778734987562566284798477330738835657480109687937851228991364051805252176204017414693480029036872510472191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogK : Rat) * L2.lo))) = N3.frac (3497576711806) 1099511627776 := root129_rdn_cert (3497576711806 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497576711849 : Int)-1) * 5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 < (17599514529152956752349423517048505249864453436914856516769036818887843304803752418172812148484665550742989997525911302823148016260544147091631833586710543937557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520475405049548932275864302387810371200153005618311822513628087391718187123632864335449201623791250154773938546749016152594110268593809673258606125665570783231 rfl
  have hInt119 : (17599514529152956752349423517048505249864453436914856516769036818887843304803752418172812148484665550742989997525911302823148016260544147091631833586710543937557 : Int) * 1099511627776 ≤ (3497576711849 : Int) * 5532650878667782067337683739949452453523791578912830942722532944530413168397156295151855715193985729791832653899259133321624477599149378764800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3012175473618233135061819437561642082323638573294519120208904857138694981273523430816406513570194479637058715352510117169030367330555569091541393874334429216768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) / q11EdgeS000G010082F02LogDown)) + ((q11EdgeS000G010082F02LogK : Rat) * L2.hi))) = N3.frac (3497576711849) 1099511627776 := root129_rup_cert (3497576711849 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082F02LogPositive.lo = N3.frac (1748788355903) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G010082F02LogPositive.hi = N3.frac (3497576711849) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497576711806 : Int) * 549755813888 = (1748788355903 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogK : Rat) * L2.lo))) = q11EdgeS000G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497576711849 : Int) * 1099511627776 = (3497576711849 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082F02LogY * q11EdgeS000G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F02LogY) * q11EdgeS000G010082F02LogP6) / ((1 : Rat) - (q11EdgeS000G010082F02LogY ^ 2))))) + ((q11EdgeS000G010082F02LogUp - q11EdgeS000G010082F02LogDown) / q11EdgeS000G010082F02LogDown)) + ((q11EdgeS000G010082F02LogK : Rat) * L2.hi))) = q11EdgeS000G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082F02LogValue : QI := ⟨((1748788355903 : Rat) / 549755813888), ((3497576711849 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082F02LogValue_exact : logI q11EdgeS000G010082F02LogArgument = q11EdgeS000G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082F02LogArgument q11EdgeS000G010082F02LogK q11EdgeS000G010082F02LogPositive q11EdgeS000G010082F02LogValue q11EdgeS000G010082F02LogK_exact q11EdgeS000G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02LogArgument = N3.frac (601864916653218854615578917901425664574935241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (601864916653218854615578917901425664574935241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601864916653218854615578917901425664574935240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F02LogPositive.lo = N3.frac (1748788355903) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082F02LogPositive.hi = N3.frac (3497576711849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082F02LogValue.lo = N3.frac (1748788355903) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082F02LogValue.hi = N3.frac (3497576711849) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748788355903 : Int) * 549755813888 = (1748788355903 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082F02LogPositive.lo = q11EdgeS000G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497576711849 : Int) * 1099511627776 = (3497576711849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082F02LogPositive.hi = q11EdgeS000G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082F02AtanMagnitude : Rat := ((24532762040587241299421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082F02AtanReduced : Rat := ((92213410850000000000 : Rat) / 24532762040587241299421)
def q11EdgeS000G010082F02AtanRatio : Rat := ((92213410850000000000 : Rat) / 24532762040587241299421)
def q11EdgeS000G010082F02AtanDown : Rat := ((4132829287 : Rat) / 1099511627776)
def q11EdgeS000G010082F02AtanUp : Rat := ((516603661 : Rat) / 137438953472)
def q11EdgeS000G010082F02AtanIndex : Nat := 0
theorem q11EdgeS000G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082F02AtanArgument = q11EdgeS000G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082F02AtanArgument = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (24532762040587241299421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532762040587241299421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082F02AtanMagnitude = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532762040587241299421 : Int) * 92213410850000000000 = (24532762040587241299421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082F02AtanArgument = q11EdgeS000G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082F02AtanMagnitude = q11EdgeS000G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G010082F02AtanMagnitude = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (24532762040587241299421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24440548629737241299420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (24532762040587241299421 : Int) = (92213410850000000000 : Int) * 1 * (24532762040587241299421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082F02AtanMagnitude) = N3.frac (92213410850000000000) (24532762040587241299421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082F02AtanReduced = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hInt14 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 24532762040587241299421 = (92213410850000000000 : Int) * 24532762040587241299421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082F02AtanMagnitude) = q11EdgeS000G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082F02AtanIndex_exact : atIdx q11EdgeS000G010082F02AtanReduced = q11EdgeS000G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G010082F02AtanReduced = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24532762040587241299421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24532762040587241299420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 24532762040587241299421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23795054753787241299420 rfl
  have hBridge13 : q11EdgeS000G010082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082F02AtanIndex]
theorem q11EdgeS000G010082F02AtanRatio_exact : (q11EdgeS000G010082F02AtanReduced - (q11EdgeS000G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082F02AtanReduced * ((q11EdgeS000G010082F02AtanIndex : Rat) / 4)) = q11EdgeS000G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G010082F02AtanReduced = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 24532762040587241299421) * (24532762040587241299421 : Int) = (92213410850000000000 : Int) * 24532762040587241299421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082F02AtanReduced - ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (24532762040587241299421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24532762040587241299421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082F02AtanReduced * ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082F02AtanReduced * ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (24532762040587241299421 : Int) = (92213410850000000000 : Int) * 24532762040587241299421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F02AtanReduced - ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F02AtanReduced * ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (24532762040587241299421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082F02AtanRatio = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hInt35 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24532762040587241299421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 24532762040587241299421 = (92213410850000000000 : Int) * 24532762040587241299421 := rfl
  have hBridge38 : ((q11EdgeS000G010082F02AtanReduced - ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F02AtanReduced * ((q11EdgeS000G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082F02AtanDown_exact : rdn q11EdgeS000G010082F02AtanRatio = q11EdgeS000G010082F02AtanDown := by
  have hBridge1 : q11EdgeS000G010082F02AtanRatio = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hInt2 : 0 < (24532762040587241299421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4132829287 : Int) * 24532762040587241299421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14119726248816955057173 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((4132829287 : Int)+1) * 24532762040587241299421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10413035791770286242247 rfl
  have hBridge5 : (rdn q11EdgeS000G010082F02AtanRatio) = N3.frac (4132829287) 1099511627776 := root129_rdn_cert (4132829287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4132829287 : Int) * 1099511627776 = (4132829287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082F02AtanRatio) = q11EdgeS000G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082F02AtanUp_exact : rup q11EdgeS000G010082F02AtanRatio = q11EdgeS000G010082F02AtanUp := by
  have hBridge1 : q11EdgeS000G010082F02AtanRatio = N3.frac (92213410850000000000) (24532762040587241299421) := rfl
  have hInt2 : 0 < (24532762040587241299421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4132829288 : Int)-1) * 24532762040587241299421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14119726248816955057172 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (4132829288 : Int) * 24532762040587241299421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10413035791770286242248 rfl
  have hBridge5 : (rup q11EdgeS000G010082F02AtanRatio) = N3.frac (4132829288) 1099511627776 := root129_rup_cert (4132829288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F02AtanUp = N3.frac (516603661) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4132829288 : Int) * 137438953472 = (516603661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082F02AtanRatio) = q11EdgeS000G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082F02AtanH0 : Rat := ((8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G010082F02AtanH1 : Rat := ((2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G010082F02AtanH2 : Rat := ((1224412659414404210407527140169030302739476876477291870505945290039657949013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082F02AtanH3 : Rat := ((144687072157387427011833956225400832993507557930079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082F02AtanH4 : Rat := ((13298030293259681557412615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F02AtanP1 : Rat := ((17080277915484928369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082F02AtanP2 : Rat := ((291735893670202169848010496793061000161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082F02AtanP3 : Rat := ((4982930141809413426336301157187354834402478545640582467409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082F02AtanP4 : Rat := ((85109831655551506471464981579576084460960813131637219256517129688365642025921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082F02AtanP5 : Rat := ((1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082F02AtanP6 : Rat := ((24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082F02AtanH6_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 6 0 = q11EdgeS000G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082F02AtanH5_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 5 1 = q11EdgeS000G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17080277915484928369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH6)) = q11EdgeS000G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 5 0 q11EdgeS000G010082F02AtanH6 q11EdgeS000G010082F02AtanH5 q11EdgeS000G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bdc7da8b0f374a51 : q11EdgeS000G010082F02AtanH4 = N3.frac (13298030293259681557412615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanH4_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 4 2 = q11EdgeS000G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH4 = N3.frac (13298030293259681557412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdc7da8b0f374a51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17080277915484928369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17080277915484928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH5) = N3.frac (-17080277915484928369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17080277915484928369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298030293259681557412615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH5)) = N3.frac (13298030293259681557412615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298030293259681557412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298030293259681557412615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH5)) = q11EdgeS000G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 4 1 q11EdgeS000G010082F02AtanH5 q11EdgeS000G010082F02AtanH4 q11EdgeS000G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ed62bd812d56cf9 : q11EdgeS000G010082F02AtanH3 = N3.frac (144687072157387427011833956225400832993507557930079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanH3_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 3 3 = q11EdgeS000G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH3 = N3.frac (144687072157387427011833956225400832993507557930079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ed62bd812d56cf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH4 = N3.frac (13298030293259681557412615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bdc7da8b0f374a51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17080277915484928369 : Int) * (13298030293259681557412615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227134053137412904406030501597993204251974935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH4) = N3.frac (-227134053137412904406030501597993204251974935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227134053137412904406030501597993204251974935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687072157387427011833956225400832993507557930079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH4)) = N3.frac (144687072157387427011833956225400832993507557930079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687072157387427011833956225400832993507557930079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687072157387427011833956225400832993507557930079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH4)) = q11EdgeS000G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 3 2 q11EdgeS000G010082F02AtanH4 q11EdgeS000G010082F02AtanH3 q11EdgeS000G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f04668ad0ab828ce : q11EdgeS000G010082F02AtanH2 = N3.frac (1224412659414404210407527140169030302739476876477291870505945290039657949013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanH2_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 2 4 = q11EdgeS000G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH2 = N3.frac (1224412659414404210407527140169030302739476876477291870505945290039657949013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f04668ad0ab828ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH3 = N3.frac (144687072157387427011833956225400832993507557930079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ed62bd812d56cf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17080277915484928369 : Int) * (144687072157387427011833956225400832993507557930079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2471295403225998739605569162445745793892811502413494465561491225511151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH3) = N3.frac (-2471295403225998739605569162445745793892811502413494465561491225511151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2471295403225998739605569162445745793892811502413494465561491225511151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224412659414404210407527140169030302739476876477291870505945290039657949013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH3)) = N3.frac (1224412659414404210407527140169030302739476876477291870505945290039657949013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224412659414404210407527140169030302739476876477291870505945290039657949013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224412659414404210407527140169030302739476876477291870505945290039657949013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH3)) = q11EdgeS000G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 2 3 q11EdgeS000G010082F02AtanH3 q11EdgeS000G010082F02AtanH2 q11EdgeS000G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2caade8add4210f2 : q11EdgeS000G010082F02AtanH1 = N3.frac (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanH1_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 1 5 = q11EdgeS000G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH1 = N3.frac (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2caade8add4210f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH2 = N3.frac (1224412659414404210407527140169030302739476876477291870505945290039657949013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f04668ad0ab828ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17080277915484928369 : Int) * (1224412659414404210407527140169030302739476876477291870505945290039657949013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20913308506036017501819478490851852608252253140967302088435084825964046394983103222427759249797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH2) = N3.frac (-20913308506036017501819478490851852608252253140967302088435084825964046394983103222427759249797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20913308506036017501819478490851852608252253140967302088435084825964046394983103222427759249797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH2)) = N3.frac (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH2)) = q11EdgeS000G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 1 4 q11EdgeS000G010082F02AtanH2 q11EdgeS000G010082F02AtanH1 q11EdgeS000G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2f053520c22400e : q11EdgeS000G010082F02AtanH0 = N3.frac (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanH0_exact : hsum (-q11EdgeS000G010082F02AtanDown ^ 2) 0 6 = q11EdgeS000G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge8 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (-17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F02AtanH0 = N3.frac (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2f053520c22400e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F02AtanH1 = N3.frac (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2caade8add4210f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17080277915484928369 : Int) * (2467044113180145109148748251147341840513515471068792981986744621949837819230244852173298782652495483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42137799082877932602344128374929645717298933416912803395776843456588317590771769902111874421670847601943518073351057227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH1) = N3.frac (-42137799082877932602344128374929645717298933416912803395776843456588317590771769902111874421670847601943518073351057227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42137799082877932602344128374929645717298933416912803395776843456588317590771769902111874421670847601943518073351057227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH1)) = N3.frac (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F02AtanDown ^ 2)) * q11EdgeS000G010082F02AtanH1)) = q11EdgeS000G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F02AtanDown ^ 2) 0 5 q11EdgeS000G010082F02AtanH1 q11EdgeS000G010082F02AtanH0 q11EdgeS000G010082F02AtanH1_exact hBridge33
theorem q11EdgeS000G010082F02AtanP0_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9241a0602686d710 : q11EdgeS000G010082F02AtanP1 = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP1_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP1 = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9241a0602686d710
  have hBridge2 : q11EdgeS000G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP0 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17080277915484928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17080277915484928369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP0 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 0 q11EdgeS000G010082F02AtanP0 q11EdgeS000G010082F02AtanP1 q11EdgeS000G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_96549516acc6476c : q11EdgeS000G010082F02AtanP2 = N3.frac (291735893670202169848010496793061000161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP2_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP2 = N3.frac (291735893670202169848010496793061000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96549516acc6476c
  have hBridge2 : q11EdgeS000G010082F02AtanP1 = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9241a0602686d710
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17080277915484928369 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (291735893670202169848010496793061000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP1 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (291735893670202169848010496793061000161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291735893670202169848010496793061000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (291735893670202169848010496793061000161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP1 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 1 q11EdgeS000G010082F02AtanP1 q11EdgeS000G010082F02AtanP2 q11EdgeS000G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac467561b04abeea : q11EdgeS000G010082F02AtanP3 = N3.frac (4982930141809413426336301157187354834402478545640582467409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP3_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP3 = N3.frac (4982930141809413426336301157187354834402478545640582467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac467561b04abeea
  have hBridge2 : q11EdgeS000G010082F02AtanP2 = N3.frac (291735893670202169848010496793061000161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96549516acc6476c
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291735893670202169848010496793061000161 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4982930141809413426336301157187354834402478545640582467409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP2 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (4982930141809413426336301157187354834402478545640582467409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4982930141809413426336301157187354834402478545640582467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4982930141809413426336301157187354834402478545640582467409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP2 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 2 q11EdgeS000G010082F02AtanP2 q11EdgeS000G010082F02AtanP3 q11EdgeS000G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d31dcb21d015c48 : q11EdgeS000G010082F02AtanP4 = N3.frac (85109831655551506471464981579576084460960813131637219256517129688365642025921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP4_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP4 = N3.frac (85109831655551506471464981579576084460960813131637219256517129688365642025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d31dcb21d015c48
  have hBridge2 : q11EdgeS000G010082F02AtanP3 = N3.frac (4982930141809413426336301157187354834402478545640582467409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac467561b04abeea
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4982930141809413426336301157187354834402478545640582467409 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (85109831655551506471464981579576084460960813131637219256517129688365642025921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP3 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (85109831655551506471464981579576084460960813131637219256517129688365642025921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85109831655551506471464981579576084460960813131637219256517129688365642025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (85109831655551506471464981579576084460960813131637219256517129688365642025921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP3 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 3 q11EdgeS000G010082F02AtanP3 q11EdgeS000G010082F02AtanP4 q11EdgeS000G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8121bfe451cdb23 : q11EdgeS000G010082F02AtanP5 = N3.frac (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP5_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP5 = N3.frac (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8121bfe451cdb23
  have hBridge2 : q11EdgeS000G010082F02AtanP4 = N3.frac (85109831655551506471464981579576084460960813131637219256517129688365642025921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d31dcb21d015c48
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85109831655551506471464981579576084460960813131637219256517129688365642025921 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP4 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP4 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 4 q11EdgeS000G010082F02AtanP4 q11EdgeS000G010082F02AtanP5 q11EdgeS000G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_75f3f85d188274ae : q11EdgeS000G010082F02AtanP6 = N3.frac (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanP6_exact : (q11EdgeS000G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G010082F02AtanP6 = N3.frac (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75f3f85d188274ae
  have hBridge2 : q11EdgeS000G010082F02AtanP5 = N3.frac (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8121bfe451cdb23
  have hBridge3 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4132829287 : Int) * (4132829287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17080277915484928369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F02AtanDown ^ 2) = (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanDown) := pow_two q11EdgeS000G010082F02AtanDown
  have hBridge10 : (q11EdgeS000G010082F02AtanDown ^ 2) = N3.frac (17080277915484928369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453699578016956454980134064398215669038722530561805155143940869069140752260474942897982726252849 : Int) * (17080277915484928369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F02AtanP5 * (q11EdgeS000G010082F02AtanDown ^ 2)) = N3.frac (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F02AtanP5 * (q11EdgeS000G010082F02AtanDown ^ 2)) = q11EdgeS000G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F02AtanDown ^ 2) 5 q11EdgeS000G010082F02AtanP5 q11EdgeS000G010082F02AtanP6 q11EdgeS000G010082F02AtanP5_exact hBridge19
def q11EdgeS000G010082F02AtanSeries : QI := ⟨((581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Rat) / (45045 * 2 ^ 520)), ((581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G010082F02AtanShifted : QI := ⟨((581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Rat) / (45045 * 2 ^ 520)), ((581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G010082F02AtanPositive : QI := ⟨((4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G010082F02AtanValue : QI := ⟨((861488008177 : Rat) / 549755813888), ((430744004089 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5cabb98592338b03 : q11EdgeS000G010082F02AtanSeries.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3ede641fb71de3c : q11EdgeS000G010082F02AtanSeries.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanSeries_exact : atser q11EdgeS000G010082F02AtanRatio = q11EdgeS000G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082F02AtanRatio q11EdgeS000G010082F02AtanDown q11EdgeS000G010082F02AtanUp q11EdgeS000G010082F02AtanH0 q11EdgeS000G010082F02AtanP6 q11EdgeS000G010082F02AtanSeries
    q11EdgeS000G010082F02AtanDown_exact q11EdgeS000G010082F02AtanUp_exact q11EdgeS000G010082F02AtanH0_exact q11EdgeS000G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02AtanDown = N3.frac (4132829287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082F02AtanUp = N3.frac (516603661) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G010082F02AtanH0 = N3.frac (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2f053520c22400e
  have hBridge7 : q11EdgeS000G010082F02AtanP6 = N3.frac (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_75f3f85d188274ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4132829287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4132829287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4132829287 : Int) * (8947453689772055385225157586862061214906713273219842559154838893569887421970763967621819037241255915077802547367496713490613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (36978298653166162850244598364173773018153265588474598118004148147112306718813700583151773457324806130495527251363595169390253405982931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) = N3.frac (36978298653166162850244598364173773018153265588474598118004148147112306718813700583151773457324806130495527251363595169390253405982931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4132829287 : Int) * (24829592798152780998897626571937569196539009409464904648527090699607294604731217467816405634492914377361802547173281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) = N3.frac (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat)) = N3.frac (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((36978298653166162850244598364173773018153265588474598118004148147112306718813700583151773457324806130495527251363595169390253405982931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) - ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat))) = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((36978298653166162850244598364173773018153265588474598118004148147112306718813700583151773457324806130495527251363595169390253405982931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (102616468300490092812741225811292998311045477125405132930095201856242346541270264314157621145304133932744227362068934780680647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (581152260094034740150693466993125158815531386630908855319872601351981049846081796217206578805038362711337277513392004647198486830459441737171918521096210105983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) + ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat))) = N3.frac (581152260094034740150693466993125158815531386630908855319872601351981049846081796217206578805038362711337277513392004647198486830459441737171918521096210105983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((516603661 : Int) * 1099511627776 - (4132829287 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082F02AtanUp - q11EdgeS000G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((581152260094034740150693466993125158815531386630908855319872601351981049846081796217206578805038362711337277513392004647198486830459441737171918521096210105983 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) + ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F02AtanUp - q11EdgeS000G010082F02AtanDown)) = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082F02AtanSeries.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cabb98592338b03
  have hBridge52 : q11EdgeS000G010082F02AtanSeries.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3ede641fb71de3c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) - ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat))) = q11EdgeS000G010082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanH0) + ((q11EdgeS000G010082F02AtanDown * q11EdgeS000G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F02AtanUp - q11EdgeS000G010082F02AtanDown)) = q11EdgeS000G010082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b0747cb56877b76 : q11EdgeS000G010082F02AtanShifted.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b250e91a62e327c : q11EdgeS000G010082F02AtanShifted.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanShifted_exact : atanS q11EdgeS000G010082F02AtanReduced = q11EdgeS000G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082F02AtanReduced q11EdgeS000G010082F02AtanRatio q11EdgeS000G010082F02AtanIndex q11EdgeS000G010082F02AtanSeries q11EdgeS000G010082F02AtanShifted
    q11EdgeS000G010082F02AtanIndex_exact q11EdgeS000G010082F02AtanRatio_exact q11EdgeS000G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02AtanSeries.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cabb98592338b03
  have hBridge5 : q11EdgeS000G010082F02AtanSeries.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3ede641fb71de3c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082F02AtanSeries.lo) = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082F02AtanSeries.hi) = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082F02AtanShifted.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0747cb56877b76
  have hBridge17 : q11EdgeS000G010082F02AtanShifted.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b250e91a62e327c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082F02AtanSeries.lo) = q11EdgeS000G010082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082F02AtanSeries.hi) = q11EdgeS000G010082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8690120c77fa97c : q11EdgeS000G010082F02AtanPositive.lo = N3.frac (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d6890a67444d296 : q11EdgeS000G010082F02AtanPositive.hi = N3.frac (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F02AtanPositive_exact : atanP q11EdgeS000G010082F02AtanMagnitude = q11EdgeS000G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082F02AtanMagnitude q11EdgeS000G010082F02AtanReduced q11EdgeS000G010082F02AtanShifted q11EdgeS000G010082F02AtanPositive
    q11EdgeS000G010082F02AtanReduced_exact q11EdgeS000G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02AtanMagnitude = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (24532762040587241299421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24440548629737241299420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082F02AtanShifted.lo = N3.frac (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0747cb56877b76
  have hBridge24 : q11EdgeS000G010082F02AtanShifted.hi = N3.frac (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b250e91a62e327c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (581152260234653903599677337055709206031564562873354458656216226842431775092406666192342921163357551123832273354286408759562248158784895801645459332718051083903 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F02AtanShifted.hi) = N3.frac (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (581152260094034740150693466992414026690208990287716558625000340873685504689602738646001019056174603249806274581694892332661529182305524241552780803066093222273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F02AtanShifted.lo) = N3.frac (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082F02AtanPositive.lo = N3.frac (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8690120c77fa97c
  have hBridge46 : q11EdgeS000G010082F02AtanPositive.hi = N3.frac (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d6890a67444d296
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F02AtanShifted.hi) = q11EdgeS000G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F02AtanShifted.lo) = q11EdgeS000G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082F02AtanValue_exact : atanI q11EdgeS000G010082F02AtanArgument = q11EdgeS000G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082F02AtanArgument q11EdgeS000G010082F02AtanMagnitude q11EdgeS000G010082F02AtanPositive q11EdgeS000G010082F02AtanValue
    q11EdgeS000G010082F02AtanMagnitude_exact q11EdgeS000G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02AtanArgument = N3.frac (24532762040587241299421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (24532762040587241299421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532762040587241299421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F02AtanPositive.lo = N3.frac (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8690120c77fa97c
  have hBridge10 : q11EdgeS000G010082F02AtanPositive.hi = N3.frac (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d6890a67444d296
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722976016354 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 525437977507258017852901864301600170754018207495799545166150802214640159141775620570674452434839294020162944051184549555943182730159187683937882512407803840112748749737951232 rfl
  have hInt13 : (4621189996001954772659944118161586214403167817309217143344520114572300534736087237065598926181606545326253969604891999330204827311329946917235317015261905395852764738665530557 : Int) * 1099511627776 < ((1722976016354 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2423559621146376192841980733570383905477954611784397523679346391303166778039195685923663573741567761157070869679334318416260643692028962917805787992861034559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G010082F02AtanPositive.lo) = N3.frac (1722976016354) 1099511627776 := root129_rdn_cert (1722976016354 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722976016356 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 525437993719543767883677870986497878410406548101087588744722172416526626041482346662939450739220969066288661723197641172311924233879154277940097700780828345878453218101428223 rfl
  have hInt17 : (4621189996004636870366205674721430297538195795754693509267657210380446711089889688081908166214709562943359029158163856925634848594347153293993855803166073494549921506719218499 : Int) * 1099511627776 ≤ (1722976016356 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2423559604934090442811204726885486197821566271179109480100775021101280311139488959831398575437186086110945152007321226799891902188308996323803572804488010054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G010082F02AtanPositive.hi) = N3.frac (1722976016356) 1099511627776 := root129_rup_cert (1722976016356 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082F02AtanValue.lo = N3.frac (861488008177) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G010082F02AtanValue.hi = N3.frac (430744004089) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722976016354 : Int) * 549755813888 = (861488008177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082F02AtanPositive.lo) = q11EdgeS000G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722976016356 : Int) * 274877906944 = (430744004089 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082F02AtanPositive.hi) = q11EdgeS000G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082F02 : EV := ⟨⟨((3217277920213 : Rat) / 1099511627776), ((50269967505 : Rat) / 17179869184)⟩, ⟨((1748788355903 : Rat) / 1099511627776), ((3497576711849 : Rat) / 2199023255552)⟩, ⟨((861488008177 : Rat) / 549755813888), ((430744004089 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G010082F02AtU_exact : edge q11EdgeS000G010082F02U q11EdgeS000G010082Y = q11EdgeS000G010082F02 := by
  refine q11Edge082_exact q11EdgeS000G010082F02U q11EdgeS000G010082Y q11EdgeS000G010082F02LogArgument q11EdgeS000G010082F02AtanArgument q11EdgeS000G010082F02LogValue q11EdgeS000G010082F02AtanValue q11EdgeS000G010082F02
    q11EdgeS000G010082F02LogArgument_exact q11EdgeS000G010082F02AtanArgument_exact q11EdgeS000G010082F02LogValue_exact q11EdgeS000G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F02U = N3.frac (24532762040587241299421) (5000324300190331645000) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (5000324300190331645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000324300190331644999 rfl
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (24532762040587241299421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532762040587241299421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082F02LogValue.lo = N3.frac (1748788355903) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082F02LogValue.hi = N3.frac (3497576711849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748788355903 : Int) * (1099511627776 : Int) = (1748788355903 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) = N3.frac (1748788355903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497576711849 : Int) * (2199023255552 : Int) = (3497576711849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) = N3.frac (3497576711849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082F02AtanValue.lo = N3.frac (861488008177) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G010082F02AtanValue.hi = N3.frac (430744004089) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748788355903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649276728127 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (649276728127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24532762040587241299421 : Int) * (649276728127 : Int) * (5497914710710159613611233771520000 : Int) = (15928551469630748008589114819514467 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (15928551469630748008589114819514467) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (861488008177 : Int) * (4295245867742312198133776384 : Int) = (124126168188084157063203125 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.lo) = N3.frac (124126168188084157063203125) (4295245867742312198133776384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15928551469630748008589114819514467 : Int) * 4295245867742312198133776384 + (124126168188084157063203125 : Int) * 5497914710710159613611233771520000) * (5497914710710159613611233771520000 : Int) = (16087432964911495729630014819514467 : Int) * 5497914710710159613611233771520000 * 4295245867742312198133776384 := rfl
  have hBridge57 : ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.lo)) = N3.frac (16087432964911495729630014819514467) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497576711849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298553456297 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298553456297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24532762040587241299421 : Int) * (1298553456297 : Int) * (10995829421420319227222467543040000 : Int) = (31857102940316404784923481014904037 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (31857102940316404784923481014904037) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (430744004089 : Int) * (2147622933871156099066888192 : Int) = (62063084094114120258828125 : Int) * 1000064860038066329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.hi) = N3.frac (62063084094114120258828125) (2147622933871156099066888192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31857102940316404784923481014904037 : Int) * 2147622933871156099066888192 + (62063084094114120258828125 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (32174865930878269080648681014904037 : Int) * 10995829421420319227222467543040000 * 2147622933871156099066888192 := rfl
  have hBridge77 : ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.hi)) = N3.frac (32174865930878269080648681014904037) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497914710710159613611233771520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3217277920213 : Int) * 5497914710710159613611233771520000 ≤ (16087432964911495729630014819514467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5080683531952513662540829417275392 rfl
  have hInt80 : (16087432964911495729630014819514467 : Int) * 1099511627776 < ((3217277920213 : Int)+1) * 5497914710710159613611233771520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417231178757645951070404354244607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.lo))) = N3.frac (3217277920213) 1099511627776 := root129_rdn_cert (3217277920213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3217277920320 : Int)-1) * 10995829421420319227222467543040000 < (32174865930878269080648681014904037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4893463641972697061316615273971711 rfl
  have hInt84 : (32174865930878269080648681014904037 : Int) * 1099511627776 ≤ (3217277920320 : Int) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6102365779447622165905852269068288 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.hi))) = N3.frac (3217277920320) 1099511627776 := root129_rup_cert (3217277920320 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082F02.g.lo = N3.frac (3217277920213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3217277920213 : Int) * 1099511627776 = (3217277920213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.lo))) = q11EdgeS000G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082F02.g.hi = N3.frac (50269967505) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3217277920320 : Int) * 17179869184 = (50269967505 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F02AtanValue.hi))) = q11EdgeS000G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082F02.l.lo = N3.frac (1748788355903) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748788355903 : Int) * 1099511627776 = (1748788355903 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.lo) = q11EdgeS000G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082F02.l.hi = N3.frac (3497576711849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497576711849 : Int) * 2199023255552 = (3497576711849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F02LogValue.hi) = q11EdgeS000G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082F02.a.lo = N3.frac (861488008177) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861488008177 : Int) * 549755813888 = (861488008177 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G010082F02AtanValue.lo = q11EdgeS000G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082F02.a.hi = N3.frac (430744004089) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430744004089 : Int) * 274877906944 = (430744004089 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G010082F02AtanValue.hi = q11EdgeS000G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082F02_exact : edge (q11EdgeS000G010082X + frequencyEdge 2) q11EdgeS000G010082Y = q11EdgeS000G010082F02 := by
  rw [q11EdgeS000G010082F02U_exact]
  exact q11EdgeS000G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
