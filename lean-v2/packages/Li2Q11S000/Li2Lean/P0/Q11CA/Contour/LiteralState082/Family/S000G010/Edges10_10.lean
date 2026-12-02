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
def q11EdgeS000G010082F01U : Rat := ((19532437740396909654421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082F01LogArgument : Rat := ((381524627395622124724646233770852597644845241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082F01AtanArgument : Rat := ((19532437740396909654421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082F01U_exact : q11EdgeS000G010082X + frequencyEdge 1 = q11EdgeS000G010082F01U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 2 + (3 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (19532437740396909654421 : Int) * 5000324300190331645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G010082X + frequencyEdge 1) = N3.frac (19532437740396909654421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082F01U = N3.frac (19532437740396909654421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532437740396909654421 : Int) * 5000324300190331645000 = (19532437740396909654421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X + frequencyEdge 1) = q11EdgeS000G010082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082F01LogArgument_exact : q11EdgeS000G010082F01U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082F01LogArgument := by
  have hBridge1 : q11EdgeS000G010082F01U = N3.frac (19532437740396909654421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532437740396909654421 : Int) * (19532437740396909654421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (381516124082481533826923733770852597644845241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082F01U * q11EdgeS000G010082F01U) = N3.frac (381516124082481533826923733770852597644845241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01U ^ 2) = (q11EdgeS000G010082F01U * q11EdgeS000G010082F01U) := pow_two q11EdgeS000G010082F01U
  have hBridge8 : (q11EdgeS000G010082F01U ^ 2) = N3.frac (381516124082481533826923733770852597644845241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381516124082481533826923733770852597644845241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082F01U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082F01LogArgument = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 = (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082F01U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082F01AtanArgument_exact : q11EdgeS000G010082F01U / q11EdgeS000G010082Y = q11EdgeS000G010082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G010082F01U = N3.frac (19532437740396909654421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532437740396909654421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (19532437740396909654421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082F01U / q11EdgeS000G010082Y) = N3.frac (19532437740396909654421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082F01AtanArgument = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532437740396909654421 : Int) * 92213410850000000000 = (19532437740396909654421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082F01U / q11EdgeS000G010082Y) = q11EdgeS000G010082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082F01LogK : Int := 4
def q11EdgeS000G010082F01LogDown : Rat := ((4096058135 : Rat) / 4294967296)
def q11EdgeS000G010082F01LogUp : Rat := ((1048590882561 : Rat) / 1099511627776)
def q11EdgeS000G010082F01LogY : Rat := ((-198909161 : Rat) / 8391025431)
theorem q11EdgeS000G010082F01LogK_exact : logRed q11EdgeS000G010082F01LogArgument = q11EdgeS000G010082F01LogK := by
  have hBridge1 : q11EdgeS000G010082F01LogArgument = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2038172784108168890351367029553652512651639 : Int) * 381524627395622124724646233770852597644845241 + (31100489992226817364951210837037168060879068 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082F01LogArgument.num = (381524627395622124724646233770852597644845241 : Int) ∧ q11EdgeS000G010082F01LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-2038172784108168890351367029553652512651639) (31100489992226817364951210837037168060879068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381524627395622124724646233770852597644845241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381524627395622124724646233770852597644845241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381524627395622124724646233770852597644845241 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (381524627395622124724646233770852597644845241 : Int) * 1 * (400051889713182878386258770161414496400000000 : Int) = (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082F01LogArgument / pow2z (4 : Int)) = N3.frac (381524627395622124724646233770852597644845241) (400051889713182878386258770161414496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400051889713182878386258770161414496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400051889713182878386258770161414496399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381524627395622124724646233770852597644845241 : Int) * 3 ≤ (4 : Int) * 400051889713182878386258770161414496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455633676665865139371096379333100192665464277 rfl
  have hBridge42 : (q11EdgeS000G010082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400051889713182878386258770161414496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400051889713182878386258770161414496399999999 rfl
  have hInt45 : (2 : Int) * 400051889713182878386258770161414496400000000 ≤ (381524627395622124724646233770852597644845241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344470102760500617401421160989728800134535723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G010082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381524627395622124724646233770852597644845241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G010082F01LogDown_exact : rdn (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK) = q11EdgeS000G010082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogArgument = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400051889713182878386258770161414496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381524627395622124724646233770852597644845241 : Int) * 1 * (400051889713182878386258770161414496400000000 : Int) = (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK) = N3.frac (381524627395622124724646233770852597644845241) (400051889713182878386258770161414496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400051889713182878386258770161414496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048590882560 : Int) * 400051889713182878386258770161414496400000000 ≤ (381524627395622124724646233770852597644845241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250146178467243899040141781787832083517014016 rfl
  have hInt18 : (381524627395622124724646233770852597644845241 : Int) * 1099511627776 < ((1048590882560 : Int)+1) * 400051889713182878386258770161414496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149905711245938979346116988373582412882985983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK)) = N3.frac (1048590882560) 1099511627776 := root129_rdn_cert (1048590882560 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F01LogDown = N3.frac (4096058135) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048590882560 : Int) * 4294967296 = (4096058135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK)) = q11EdgeS000G010082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F01LogUp_exact : rup (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK) = q11EdgeS000G010082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G010082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogArgument = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400051889713182878386258770161414496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381524627395622124724646233770852597644845241 : Int) * 1 * (400051889713182878386258770161414496400000000 : Int) = (381524627395622124724646233770852597644845241 : Int) * 25003243107073929899141173135088406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK) = N3.frac (381524627395622124724646233770852597644845241) (400051889713182878386258770161414496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400051889713182878386258770161414496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048590882561 : Int)-1) * 400051889713182878386258770161414496400000000 < (381524627395622124724646233770852597644845241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250146178467243899040141781787832083517014015 rfl
  have hInt18 : (381524627395622124724646233770852597644845241 : Int) * 1099511627776 ≤ (1048590882561 : Int) * 400051889713182878386258770161414496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149905711245938979346116988373582412882985984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK)) = N3.frac (1048590882561) 1099511627776 := root129_rup_cert (1048590882561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F01LogUp = N3.frac (1048590882561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048590882561 : Int) * 1099511627776 = (1048590882561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082F01LogArgument / pow2z q11EdgeS000G010082F01LogK)) = q11EdgeS000G010082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F01LogY_exact : logCoordinate q11EdgeS000G010082F01LogDown = q11EdgeS000G010082F01LogY := by
  have hBridge1 : q11EdgeS000G010082F01LogDown = N3.frac (4096058135) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((4096058135 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-198909161 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082F01LogDown - (1 : Rat)) = N3.frac (-198909161) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((4096058135 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (8391025431 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082F01LogDown + (1 : Rat)) = N3.frac (8391025431) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198909161 : Int) * 4294967296 * (8391025431 : Int) = (-198909161 : Int) * 4294967296 * (8391025431 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082F01LogDown - (1 : Rat)) / (q11EdgeS000G010082F01LogDown + (1 : Rat))) = N3.frac (-198909161) (8391025431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082F01LogDown = ((q11EdgeS000G010082F01LogDown - (1 : Rat)) / (q11EdgeS000G010082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082F01LogDown = N3.frac (-198909161) (8391025431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt23 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198909161 : Int) * 8391025431 = (-198909161 : Int) * 8391025431 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082F01LogDown = q11EdgeS000G010082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082F01LogH0 : Rat := ((60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532 : Rat) / 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035)
def q11EdgeS000G010082F01LogH1 : Rat := ((286822718206815831770551698813956129824607007203752932491324454460120280475301057 : Rat) / 860178024080409890594469401086033216652968156356477474189270084093541417744542435)
def q11EdgeS000G010082F01LogH2 : Rat := ((2444345661090412972950614645543255974837521616120950757072672 : Rat) / 12216822621279650082444844002489244785910316843294028753062835)
def q11EdgeS000G010082F01LogH3 : Rat := ((4959638300732258611897102624988167656101 : Rat) / 34702294358047478340110028688721361743847)
def q11EdgeS000G010082F01LogH4 : Rat := ((7826853225348925340 : Rat) / 70409307783688735761)
def q11EdgeS000G010082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F01LogP1 : Rat := ((39564854329723921 : Rat) / 70409307783688735761)
def q11EdgeS000G010082F01LogP2 : Rat := ((1565377698132273698062932079614241 : Rat) / 4957470622578211191444289812674480249121)
def q11EdgeS000G010082F01LogP3 : Rat := ((61933940597601954026027650912333891532905709958961 : Rat) / 349052074893704288069852685785406993883151909808400821516081)
def q11EdgeS000G010082F01LogP4 : Rat := ((2450407337809895797976895687033030330985208587711009167651370006081 : Rat) / 24576514973725996874127697173886663332941947324470784976836288116958326221272641)
def q11EdgeS000G010082F01LogP5 : Rat := ((96950009368935122472019768341057451559521071176703040453734334815529956600821163601 : Rat) / 1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801)
def q11EdgeS000G010082F01LogP6 : Rat := ((3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521 : Rat) / 121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561)
theorem q11EdgeS000G010082F01LogH6_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 6 0 = q11EdgeS000G010082F01LogH6 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082F01LogH5_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 5 1 = q11EdgeS000G010082F01LogH5 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 70409307783688735761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH6)) = q11EdgeS000G010082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 5 0 q11EdgeS000G010082F01LogH6 q11EdgeS000G010082F01LogH5 q11EdgeS000G010082F01LogH6_exact hBridge32
theorem q11EdgeS000G010082F01LogH4_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 4 2 = q11EdgeS000G010082F01LogH4 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH4 = N3.frac (7826853225348925340) (70409307783688735761) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (1 : Int) * (70409307783688735761 : Int) = (3596804939065811 : Int) * 70409307783688735761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH5) = N3.frac (3596804939065811) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70409307783688735761 + (3596804939065811 : Int) * 9) * (70409307783688735761 : Int) = (7826853225348925340 : Int) * 9 * 70409307783688735761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH5)) = N3.frac (7826853225348925340) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7826853225348925340 : Int) * 70409307783688735761 = (7826853225348925340 : Int) * 70409307783688735761 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH5)) = q11EdgeS000G010082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 4 1 q11EdgeS000G010082F01LogH5 q11EdgeS000G010082F01LogH4 q11EdgeS000G010082F01LogH5_exact hBridge32
theorem q11EdgeS000G010082F01LogH3_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 3 3 = q11EdgeS000G010082F01LogH3 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH3 = N3.frac (4959638300732258611897102624988167656101) (34702294358047478340110028688721361743847) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH4 = N3.frac (7826853225348925340) (70409307783688735761) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (7826853225348925340 : Int) * (4957470622578211191444289812674480249121 : Int) = (309668307721060064687544616241058140 : Int) * 70409307783688735761 * 70409307783688735761 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH4) = N3.frac (309668307721060064687544616241058140) (4957470622578211191444289812674480249121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34702294358047478340110028688721361743847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4957470622578211191444289812674480249121 + (309668307721060064687544616241058140 : Int) * 7) * (34702294358047478340110028688721361743847 : Int) = (4959638300732258611897102624988167656101 : Int) * 7 * 4957470622578211191444289812674480249121 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH4)) = N3.frac (4959638300732258611897102624988167656101) (34702294358047478340110028688721361743847) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34702294358047478340110028688721361743847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34702294358047478340110028688721361743847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4959638300732258611897102624988167656101 : Int) * 34702294358047478340110028688721361743847 = (4959638300732258611897102624988167656101 : Int) * 34702294358047478340110028688721361743847 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH4)) = q11EdgeS000G010082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 3 2 q11EdgeS000G010082F01LogH4 q11EdgeS000G010082F01LogH3 q11EdgeS000G010082F01LogH4_exact hBridge32
theorem q11EdgeS000G010082F01LogH2_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 2 4 = q11EdgeS000G010082F01LogH2 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH2 = N3.frac (2444345661090412972950614645543255974837521616120950757072672) (12216822621279650082444844002489244785910316843294028753062835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH3 = N3.frac (4959638300732258611897102624988167656101) (34702294358047478340110028688721361743847) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34702294358047478340110028688721361743847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2443364524255930016488968800497848957182063368658805750612567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (4959638300732258611897102624988167656101 : Int) * (2443364524255930016488968800497848957182063368658805750612567 : Int) = (196227366896591292329169009081403531091649492429001292021 : Int) * 70409307783688735761 * 34702294358047478340110028688721361743847 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH3) = N3.frac (196227366896591292329169009081403531091649492429001292021) (2443364524255930016488968800497848957182063368658805750612567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2443364524255930016488968800497848957182063368658805750612567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12216822621279650082444844002489244785910316843294028753062835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2443364524255930016488968800497848957182063368658805750612567 + (196227366896591292329169009081403531091649492429001292021 : Int) * 5) * (12216822621279650082444844002489244785910316843294028753062835 : Int) = (2444345661090412972950614645543255974837521616120950757072672 : Int) * 5 * 2443364524255930016488968800497848957182063368658805750612567 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH3)) = N3.frac (2444345661090412972950614645543255974837521616120950757072672) (12216822621279650082444844002489244785910316843294028753062835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12216822621279650082444844002489244785910316843294028753062835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12216822621279650082444844002489244785910316843294028753062835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2444345661090412972950614645543255974837521616120950757072672 : Int) * 12216822621279650082444844002489244785910316843294028753062835 = (2444345661090412972950614645543255974837521616120950757072672 : Int) * 12216822621279650082444844002489244785910316843294028753062835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH3)) = q11EdgeS000G010082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 2 3 q11EdgeS000G010082F01LogH3 q11EdgeS000G010082F01LogH2 q11EdgeS000G010082F01LogH3_exact hBridge32
theorem q11EdgeS000G010082F01LogH1_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 1 5 = q11EdgeS000G010082F01LogH1 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH1 = N3.frac (286822718206815831770551698813956129824607007203752932491324454460120280475301057) (860178024080409890594469401086033216652968156356477474189270084093541417744542435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH2 = N3.frac (2444345661090412972950614645543255974837521616120950757072672) (12216822621279650082444844002489244785910316843294028753062835) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12216822621279650082444844002489244785910316843294028753062835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (2444345661090412972950614645543255974837521616120950757072672 : Int) * (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) = (96710180012534905728565118611724273617621751593774428234426428939807893786912 : Int) * 70409307783688735761 * 12216822621279650082444844002489244785910316843294028753062835 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH2) = N3.frac (96710180012534905728565118611724273617621751593774428234426428939807893786912) (860178024080409890594469401086033216652968156356477474189270084093541417744542435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 860178024080409890594469401086033216652968156356477474189270084093541417744542435 + (96710180012534905728565118611724273617621751593774428234426428939807893786912 : Int) * 3) * (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) = (286822718206815831770551698813956129824607007203752932491324454460120280475301057 : Int) * 3 * 860178024080409890594469401086033216652968156356477474189270084093541417744542435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH2)) = N3.frac (286822718206815831770551698813956129824607007203752932491324454460120280475301057) (860178024080409890594469401086033216652968156356477474189270084093541417744542435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286822718206815831770551698813956129824607007203752932491324454460120280475301057 : Int) * 860178024080409890594469401086033216652968156356477474189270084093541417744542435 = (286822718206815831770551698813956129824607007203752932491324454460120280475301057 : Int) * 860178024080409890594469401086033216652968156356477474189270084093541417744542435 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH2)) = q11EdgeS000G010082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 1 4 q11EdgeS000G010082F01LogH2 q11EdgeS000G010082F01LogH1 q11EdgeS000G010082F01LogH2_exact hBridge32
theorem q11EdgeS000G010082F01LogH0_exact : hsum (q11EdgeS000G010082F01LogY ^ 2) 0 6 = q11EdgeS000G010082F01LogH0 := by
  have hBridge1 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt2 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge6 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge8 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F01LogH0 = N3.frac (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532) (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F01LogH1 = N3.frac (286822718206815831770551698813956129824607007203752932491324454460120280475301057) (860178024080409890594469401086033216652968156356477474189270084093541417744542435) := rfl
  have hInt19 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (860178024080409890594469401086033216652968156356477474189270084093541417744542435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39564854329723921 : Int) * (286822718206815831770551698813956129824607007203752932491324454460120280475301057 : Int) * (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) = (11348099064308121467919844439288825905064286495147897725387771123632105327221133936186686169484497 : Int) * 70409307783688735761 * 860178024080409890594469401086033216652968156356477474189270084093541417744542435 := rfl
  have hBridge23 : ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH1) = N3.frac (11348099064308121467919844439288825905064286495147897725387771123632105327221133936186686169484497) (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 + (11348099064308121467919844439288825905064286495147897725387771123632105327221133936186686169484497 : Int) * 1) * (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) = (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532 : Int) * 1 * 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH1)) = N3.frac (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532) (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532 : Int) * 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 = (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532 : Int) * 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F01LogY ^ 2) * q11EdgeS000G010082F01LogH1)) = q11EdgeS000G010082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 0 5 q11EdgeS000G010082F01LogH1 q11EdgeS000G010082F01LogH0 q11EdgeS000G010082F01LogH1_exact hBridge32
theorem q11EdgeS000G010082F01LogP0_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F01LogP0 := by
  have hBridge1 : q11EdgeS000G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082F01LogP1_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F01LogP1 := by
  have hBridge1 : q11EdgeS000G010082F01LogP1 = N3.frac (39564854329723921) (70409307783688735761) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39564854329723921 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 1 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP0 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39564854329723921 : Int) * 70409307783688735761 = (39564854329723921 : Int) * 70409307783688735761 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP0 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 0 q11EdgeS000G010082F01LogP0 q11EdgeS000G010082F01LogP1 q11EdgeS000G010082F01LogP0_exact hBridge19
theorem q11EdgeS000G010082F01LogP2_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F01LogP2 := by
  have hBridge1 : q11EdgeS000G010082F01LogP2 = N3.frac (1565377698132273698062932079614241) (4957470622578211191444289812674480249121) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP1 = N3.frac (39564854329723921) (70409307783688735761) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39564854329723921 : Int) * (39564854329723921 : Int) * (4957470622578211191444289812674480249121 : Int) = (1565377698132273698062932079614241 : Int) * 70409307783688735761 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP1 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (1565377698132273698062932079614241) (4957470622578211191444289812674480249121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1565377698132273698062932079614241 : Int) * 4957470622578211191444289812674480249121 = (1565377698132273698062932079614241 : Int) * 4957470622578211191444289812674480249121 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP1 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 1 q11EdgeS000G010082F01LogP1 q11EdgeS000G010082F01LogP2 q11EdgeS000G010082F01LogP1_exact hBridge19
theorem q11EdgeS000G010082F01LogP3_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F01LogP3 := by
  have hBridge1 : q11EdgeS000G010082F01LogP3 = N3.frac (61933940597601954026027650912333891532905709958961) (349052074893704288069852685785406993883151909808400821516081) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP2 = N3.frac (1565377698132273698062932079614241) (4957470622578211191444289812674480249121) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (4957470622578211191444289812674480249121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349052074893704288069852685785406993883151909808400821516081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1565377698132273698062932079614241 : Int) * (39564854329723921 : Int) * (349052074893704288069852685785406993883151909808400821516081 : Int) = (61933940597601954026027650912333891532905709958961 : Int) * 4957470622578211191444289812674480249121 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP2 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (61933940597601954026027650912333891532905709958961) (349052074893704288069852685785406993883151909808400821516081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349052074893704288069852685785406993883151909808400821516081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349052074893704288069852685785406993883151909808400821516081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61933940597601954026027650912333891532905709958961 : Int) * 349052074893704288069852685785406993883151909808400821516081 = (61933940597601954026027650912333891532905709958961 : Int) * 349052074893704288069852685785406993883151909808400821516081 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP2 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 2 q11EdgeS000G010082F01LogP2 q11EdgeS000G010082F01LogP3 q11EdgeS000G010082F01LogP2_exact hBridge19
theorem q11EdgeS000G010082F01LogP4_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F01LogP4 := by
  have hBridge1 : q11EdgeS000G010082F01LogP4 = N3.frac (2450407337809895797976895687033030330985208587711009167651370006081) (24576514973725996874127697173886663332941947324470784976836288116958326221272641) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP3 = N3.frac (61933940597601954026027650912333891532905709958961) (349052074893704288069852685785406993883151909808400821516081) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (349052074893704288069852685785406993883151909808400821516081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24576514973725996874127697173886663332941947324470784976836288116958326221272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61933940597601954026027650912333891532905709958961 : Int) * (39564854329723921 : Int) * (24576514973725996874127697173886663332941947324470784976836288116958326221272641 : Int) = (2450407337809895797976895687033030330985208587711009167651370006081 : Int) * 349052074893704288069852685785406993883151909808400821516081 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP3 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (2450407337809895797976895687033030330985208587711009167651370006081) (24576514973725996874127697173886663332941947324470784976836288116958326221272641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24576514973725996874127697173886663332941947324470784976836288116958326221272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24576514973725996874127697173886663332941947324470784976836288116958326221272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2450407337809895797976895687033030330985208587711009167651370006081 : Int) * 24576514973725996874127697173886663332941947324470784976836288116958326221272641 = (2450407337809895797976895687033030330985208587711009167651370006081 : Int) * 24576514973725996874127697173886663332941947324470784976836288116958326221272641 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP3 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 3 q11EdgeS000G010082F01LogP3 q11EdgeS000G010082F01LogP4 q11EdgeS000G010082F01LogP3_exact hBridge19
theorem q11EdgeS000G010082F01LogP5_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F01LogP5 := by
  have hBridge1 : q11EdgeS000G010082F01LogP5 = N3.frac (96950009368935122472019768341057451559521071176703040453734334815529956600821163601) (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP4 = N3.frac (2450407337809895797976895687033030330985208587711009167651370006081) (24576514973725996874127697173886663332941947324470784976836288116958326221272641) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (24576514973725996874127697173886663332941947324470784976836288116958326221272641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2450407337809895797976895687033030330985208587711009167651370006081 : Int) * (39564854329723921 : Int) * (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 : Int) = (96950009368935122472019768341057451559521071176703040453734334815529956600821163601 : Int) * 24576514973725996874127697173886663332941947324470784976836288116958326221272641 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP4 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (96950009368935122472019768341057451559521071176703040453734334815529956600821163601) (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96950009368935122472019768341057451559521071176703040453734334815529956600821163601 : Int) * 1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 = (96950009368935122472019768341057451559521071176703040453734334815529956600821163601 : Int) * 1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP4 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 4 q11EdgeS000G010082F01LogP4 q11EdgeS000G010082F01LogP5 q11EdgeS000G010082F01LogP4_exact hBridge19
theorem q11EdgeS000G010082F01LogP6_exact : (q11EdgeS000G010082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F01LogP6 := by
  have hBridge1 : q11EdgeS000G010082F01LogP6 = N3.frac (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521) (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561) := rfl
  have hBridge2 : q11EdgeS000G010082F01LogP5 = N3.frac (96950009368935122472019768341057451559521071176703040453734334815529956600821163601) (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801) := rfl
  have hBridge3 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hInt4 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge8 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge10 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge9.trans hBridge8
  have hInt11 : (1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96950009368935122472019768341057451559521071176703040453734334815529956600821163601 : Int) * (39564854329723921 : Int) * (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 : Int) = (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521 : Int) * 1730415407035508596962110009423791309692244552438401435485020035643473000966753291941559369787614801 * 70409307783688735761 := rfl
  have hBridge15 : (q11EdgeS000G010082F01LogP5 * (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521) (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521 : Int) * 121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 = (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521 : Int) * 121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 := rfl
  have hBridge19 : (q11EdgeS000G010082F01LogP5 * (q11EdgeS000G010082F01LogY ^ 2)) = q11EdgeS000G010082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01LogY ^ 2) 5 q11EdgeS000G010082F01LogP5 q11EdgeS000G010082F01LogP6 q11EdgeS000G010082F01LogP5_exact hBridge19
def q11EdgeS000G010082F01LogPositive : QI := ⟨((2996355950955 : Rat) / 1099511627776), ((2996355950957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082F01LogPositive_exact : logPos q11EdgeS000G010082F01LogArgument q11EdgeS000G010082F01LogK = q11EdgeS000G010082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082F01LogArgument q11EdgeS000G010082F01LogK q11EdgeS000G010082F01LogDown q11EdgeS000G010082F01LogUp q11EdgeS000G010082F01LogY q11EdgeS000G010082F01LogH0 q11EdgeS000G010082F01LogP6 q11EdgeS000G010082F01LogPositive
    q11EdgeS000G010082F01LogDown_exact q11EdgeS000G010082F01LogUp_exact q11EdgeS000G010082F01LogY_exact q11EdgeS000G010082F01LogH0_exact q11EdgeS000G010082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01LogDown = N3.frac (4096058135) (4294967296) := rfl
  have hBridge5 : q11EdgeS000G010082F01LogUp = N3.frac (1048590882561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F01LogY = N3.frac (-198909161) (8391025431) := rfl
  have hBridge7 : q11EdgeS000G010082F01LogH0 = N3.frac (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532) (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035) := rfl
  have hBridge8 : q11EdgeS000G010082F01LogP6 = N3.frac (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521) (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (4096058135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4096058134 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (8391025431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8391025430 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198909161 : Int) * 1 < (0 : Int) * 8391025431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198909160 rfl
  have hBridge16 : q11EdgeS000G010082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082F01LogY) = N3.frac (198909161) (8391025431) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198909161) (8391025431))
  have hInt18 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198909161 : Int) * (60575887345307109015141770174271984665133623621839198139701089018645187139163586351890764628736002532 : Int) * (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) = (-12049098928685554341537385801419264255546595027509816178880704407485027530539019203005642755950354754133995652 : Int) * 8391025431 * 60564539246242800893673850329832695839228559335344050241975701247521555033836365217954577942566518035 := rfl
  have hBridge22 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0) = N3.frac (-12049098928685554341537385801419264255546595027509816178880704407485027530539019203005642755950354754133995652) (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12049098928685554341537385801419264255546595027509816178880704407485027530539019203005642755950354754133995652 : Int) * (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) = (-24098197857371108683074771602838528511093190055019632357761408814970055061078038406011285511900709508267991304 : Int) * 1 * 508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) = N3.frac (-24098197857371108683074771602838528511093190055019632357761408814970055061078038406011285511900709508267991304) (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1022340310582625802372408035791070382559654991545892236427980946994967443655887288116194571292405264141401474762436059213544004791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198909161 : Int) * (3835812997947287486189605395617331083489651705502716467410703062790463633241174601366265136304199521 : Int) * (1022340310582625802372408035791070382559654991545892236427980946994967443655887288116194571292405264141401474762436059213544004791 : Int) = (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 8391025431 * 121837350987600147385658428210175493932388129779926564547195560393835188658467943584545497880568306925132649471341598561 := rfl
  have hBridge32 : ((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) = N3.frac (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881) (1022340310582625802372408035791070382559654991545892236427980946994967443655887288116194571292405264141401474762436059213544004791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (8391025431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198909161 : Int) * (-198909161 : Int) * (70409307783688735761 : Int) = (39564854329723921 : Int) * 8391025431 * 8391025431 := rfl
  have hBridge37 : (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) = N3.frac (39564854329723921) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082F01LogY ^ 2) = (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogY) := pow_two q11EdgeS000G010082F01LogY
  have hBridge39 : (q11EdgeS000G010082F01LogY ^ 2) = N3.frac (39564854329723921) (70409307783688735761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 70409307783688735761 - (39564854329723921 : Int) * 1) * (70409307783688735761 : Int) = (70369742929359011840 : Int) * 1 * 70409307783688735761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2)) = N3.frac (70369742929359011840) (70409307783688735761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1022340310582625802372408035791070382559654991545892236427980946994967443655887288116194571292405264141401474762436059213544004791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70409307783688735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1021765830492750855509840625657549328421406736463995015360921399143742348081965605088959856254213511691140281640966541150299095040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (70369742929359011840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 70409307783688735761 * (1021765830492750855509840625657549328421406736463995015360921399143742348081965605088959856254213511691140281640966541150299095040 : Int) = (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 1022340310582625802372408035791070382559654991545892236427980946994967443655887288116194571292405264141401474762436059213544004791 * (70369742929359011840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))) = N3.frac (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881) (1021765830492750855509840625657549328421406736463995015360921399143742348081965605088959856254213511691140281640966541150299095040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1021765830492750855509840625657549328421406736463995015360921399143742348081965605088959856254213511691140281640966541150299095040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * (510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 : Int) = (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 1 * 1021765830492750855509840625657549328421406736463995015360921399143742348081965605088959856254213511691140281640966541150299095040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2)))) = N3.frac (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881) (510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G010082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G010082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048590882561 : Int) * 4294967296 - (4096058135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge71 : (q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048590882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4096058135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 4294967296 * (1048590882560 : Int) = (1 : Int) * 1099511627776 * (4096058135 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) / q11EdgeS000G010082F01LogDown) = N3.frac (1) (1048590882560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24098197857371108683074771602838528511093190055019632357761408814970055061078038406011285511900709508267991304 : Int) * 510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 - (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085) * (3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640 : Int) = (-169578398828403506418655875443050846596024386300936306983821312577986427224343985045576672950323883948477649135716360391206287103 : Int) * 508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 * 510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) = N3.frac (-169578398828403506418655875443050846596024386300936306983821312577986427224343985045576672950323883948477649135716360391206287103) (3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-169578398828403506418655875443050846596024386300936306983821312577986427224343985045576672950323883948477649135716360391206287103 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640) * (341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000 : Int) = (929422289424054526732287591036583041114911006628940027625775118128109045856722576015592824655372059802768628646121554698983767384459560302710577 : Int) * 3576180406724627994284442189801422649474923577623982553763224897003098218286879617811359496889747290918990985743382894026046832640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogK : Rat) * L2.lo)) = N3.frac (929422289424054526732287591036583041114911006628940027625775118128109045856722576015592824655372059802768628646121554698983767384459560302710577) (341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24098197857371108683074771602838528511093190055019632357761408814970055061078038406011285511900709508267991304 : Int) * 510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 + (762978345174589676103773496163316402876147572923764415753546788639781440089013750612273251965818967498711881 : Int) * 508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085) * (1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880 : Int) = (-56526132942801168802658059536868863710190519118216625781185082185684575134598110001539910929692563813301941202731631615408106923 : Int) * 508198589032020913499486805137313888762254728804364382714959812852011794009587006036460721318947310240805148085 * 510882915246375427754920312828774664210703368231997507680460699571871174040982802544479928127106755845570140820483270575149547520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) = N3.frac (-56526132942801168802658059536868863710190519118216625781185082185684575134598110001539910929692563813301941202731631615408106923) (1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048590882560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56526132942801168802658059536868863710190519118216625781185082185684575134598110001539910929692563813301941202731631615408106923 : Int) * 1048590882560 + (1 : Int) * 1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880) * (238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176 : Int) = (-11305226588332869560556000019845820581533073829734943283379089957363167101278614589570746258710059285404820669438886323526047215 : Int) * 1192060135574875998094814063267140883158307859207994184587741632334366072762293205937119832296582430306330328581127631342015610880 * 1048590882560 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) / q11EdgeS000G010082F01LogDown)) = N3.frac (-11305226588332869560556000019845820581533073829734943283379089957363167101278614589570746258710059285404820669438886323526047215) (238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11305226588332869560556000019845820581533073829734943283379089957363167101278614589570746258710059285404820669438886323526047215 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176) * (113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000 : Int) = (309807429808126591277216991658529378225048551066194916801715925858530539182116349044522936789230812166090963764001452385661047983495210349269061 : Int) * 238412027114975199618962812653428176631661571841598836917548326466873214552458641187423966459316486061266065716225526268403122176 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) / q11EdgeS000G010082F01LogDown)) + ((q11EdgeS000G010082F01LogK : Rat) * L2.hi)) = N3.frac (309807429808126591277216991658529378225048551066194916801715925858530539182116349044522936789230812166090963764001452385661047983495210349269061) (113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996355950955 : Int) * 341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000 ≤ (929422289424054526732287591036583041114911006628940027625775118128109045856722576015592824655372059802768628646121554698983767384459560302710577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114636839775159632318199556389934231293696430630391303415495656584149460194327610805092324901485684668116978766362558874949154478537822282186752 rfl
  have hInt115 : (929422289424054526732287591036583041114911006628940027625775118128109045856722576015592824655372059802768628646121554698983767384459560302710577 : Int) * 1099511627776 < ((2996355950955 : Int)+1) * 341051140472853469303554743747846856067173345339201217056581964206991025761306726246963452996229867069148157667482652094464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226414300697693836985355187357912624773476914708809913641086307622841565566979115441871128094744182401031178901120093219514845521462177717813247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogK : Rat) * L2.lo))) = N3.frac (2996355950955) 1099511627776 := root129_rdn_cert (2996355950955 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996355950957 : Int)-1) * 113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000 < (309807429808126591277216991658529378225048551066194916801715925858530539182116349044522936789230812166090963764001452385661047983495210349269061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43732888984254283707263310336952909842882259482496597190193625409658115592482489863208370130881180173400538739476102428333113024346751905038335 rfl
  have hInt119 : (309807429808126591277216991658529378225048551066194916801715925858530539182116349044522936789230812166090963764001452385661047983495210349269061 : Int) * 1099511627776 ≤ (2996355950957 : Int) * 113683713490951156434518247915948952022391115113067072352193988068997008587102242082321150998743289023049385889160884031488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69950824506696872727254937578996042179508855630570475162000362659338892994619752219112780867862108849648847149684781603154886975653248094961664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) / q11EdgeS000G010082F01LogDown)) + ((q11EdgeS000G010082F01LogK : Rat) * L2.hi))) = N3.frac (2996355950957) 1099511627776 := root129_rup_cert (2996355950957 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082F01LogPositive.lo = N3.frac (2996355950955) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082F01LogPositive.hi = N3.frac (2996355950957) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996355950955 : Int) * 1099511627776 = (2996355950955 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogK : Rat) * L2.lo))) = q11EdgeS000G010082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996355950957 : Int) * 1099511627776 = (2996355950957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082F01LogY * q11EdgeS000G010082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082F01LogY) * q11EdgeS000G010082F01LogP6) / ((1 : Rat) - (q11EdgeS000G010082F01LogY ^ 2))))) + ((q11EdgeS000G010082F01LogUp - q11EdgeS000G010082F01LogDown) / q11EdgeS000G010082F01LogDown)) + ((q11EdgeS000G010082F01LogK : Rat) * L2.hi))) = q11EdgeS000G010082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082F01LogValue : QI := ⟨((2996355950955 : Rat) / 1099511627776), ((2996355950957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082F01LogValue_exact : logI q11EdgeS000G010082F01LogArgument = q11EdgeS000G010082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082F01LogArgument q11EdgeS000G010082F01LogK q11EdgeS000G010082F01LogPositive q11EdgeS000G010082F01LogValue q11EdgeS000G010082F01LogK_exact q11EdgeS000G010082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01LogArgument = N3.frac (381524627395622124724646233770852597644845241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (381524627395622124724646233770852597644845241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381524627395622124724646233770852597644845240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F01LogPositive.lo = N3.frac (2996355950955) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082F01LogPositive.hi = N3.frac (2996355950957) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082F01LogValue.lo = N3.frac (2996355950955) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082F01LogValue.hi = N3.frac (2996355950957) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996355950955 : Int) * 1099511627776 = (2996355950955 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082F01LogPositive.lo = q11EdgeS000G010082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996355950957 : Int) * 1099511627776 = (2996355950957 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082F01LogPositive.hi = q11EdgeS000G010082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082F01AtanMagnitude : Rat := ((19532437740396909654421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082F01AtanReduced : Rat := ((92213410850000000000 : Rat) / 19532437740396909654421)
def q11EdgeS000G010082F01AtanRatio : Rat := ((92213410850000000000 : Rat) / 19532437740396909654421)
def q11EdgeS000G010082F01AtanDown : Rat := ((5190837867 : Rat) / 1099511627776)
def q11EdgeS000G010082F01AtanUp : Rat := ((1297709467 : Rat) / 274877906944)
def q11EdgeS000G010082F01AtanIndex : Nat := 0
theorem q11EdgeS000G010082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082F01AtanArgument = q11EdgeS000G010082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082F01AtanArgument = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (19532437740396909654421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532437740396909654421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082F01AtanMagnitude = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532437740396909654421 : Int) * 92213410850000000000 = (19532437740396909654421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082F01AtanArgument = q11EdgeS000G010082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082F01AtanMagnitude = q11EdgeS000G010082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G010082F01AtanMagnitude = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (19532437740396909654421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19440224329546909654420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (19532437740396909654421 : Int) = (92213410850000000000 : Int) * 1 * (19532437740396909654421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082F01AtanMagnitude) = N3.frac (92213410850000000000) (19532437740396909654421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082F01AtanReduced = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hInt14 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 19532437740396909654421 = (92213410850000000000 : Int) * 19532437740396909654421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082F01AtanMagnitude) = q11EdgeS000G010082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082F01AtanIndex_exact : atIdx q11EdgeS000G010082F01AtanReduced = q11EdgeS000G010082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G010082F01AtanReduced = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532437740396909654421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532437740396909654420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 19532437740396909654421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18794730453596909654420 rfl
  have hBridge13 : q11EdgeS000G010082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082F01AtanIndex]
theorem q11EdgeS000G010082F01AtanRatio_exact : (q11EdgeS000G010082F01AtanReduced - (q11EdgeS000G010082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082F01AtanReduced * ((q11EdgeS000G010082F01AtanIndex : Rat) / 4)) = q11EdgeS000G010082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G010082F01AtanReduced = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 19532437740396909654421) * (19532437740396909654421 : Int) = (92213410850000000000 : Int) * 19532437740396909654421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082F01AtanReduced - ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (19532437740396909654421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532437740396909654421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082F01AtanReduced * ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082F01AtanReduced * ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (19532437740396909654421 : Int) = (92213410850000000000 : Int) * 19532437740396909654421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F01AtanReduced - ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F01AtanReduced * ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (19532437740396909654421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082F01AtanRatio = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hInt35 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532437740396909654421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 19532437740396909654421 = (92213410850000000000 : Int) * 19532437740396909654421 := rfl
  have hBridge38 : ((q11EdgeS000G010082F01AtanReduced - ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F01AtanReduced * ((q11EdgeS000G010082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082F01AtanDown_exact : rdn q11EdgeS000G010082F01AtanRatio = q11EdgeS000G010082F01AtanDown := by
  have hBridge1 : q11EdgeS000G010082F01AtanRatio = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hInt2 : 0 < (19532437740396909654421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5190837867 : Int) * 19532437740396909654421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8788365525653589239993 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((5190837867 : Int)+1) * 19532437740396909654421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10744072214743320414427 rfl
  have hBridge5 : (rdn q11EdgeS000G010082F01AtanRatio) = N3.frac (5190837867) 1099511627776 := root129_rdn_cert (5190837867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5190837867 : Int) * 1099511627776 = (5190837867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082F01AtanRatio) = q11EdgeS000G010082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082F01AtanUp_exact : rup q11EdgeS000G010082F01AtanRatio = q11EdgeS000G010082F01AtanUp := by
  have hBridge1 : q11EdgeS000G010082F01AtanRatio = N3.frac (92213410850000000000) (19532437740396909654421) := rfl
  have hInt2 : 0 < (19532437740396909654421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5190837868 : Int)-1) * 19532437740396909654421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8788365525653589239992 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (5190837868 : Int) * 19532437740396909654421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10744072214743320414428 rfl
  have hBridge5 : (rup q11EdgeS000G010082F01AtanRatio) = N3.frac (5190837868) 1099511627776 := root129_rup_cert (5190837868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F01AtanUp = N3.frac (1297709467) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5190837868 : Int) * 274877906944 = (1297709467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082F01AtanRatio) = q11EdgeS000G010082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082F01AtanH0 : Rat := ((994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G010082F01AtanH1 : Rat := ((822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G010082F01AtanH2 : Rat := ((136045058132848731656994015354526200768100350250467925436179787597405854757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G010082F01AtanH3 : Rat := ((16076239324816276154962401578885543090925968607191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G010082F01AtanH4 : Rat := ((13297941512581067591780735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F01AtanP1 : Rat := ((26944797761481109689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082F01AtanP2 : Rat := ((726022126407117419663156679190849676721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082F01AtanP3 : Rat := ((19562519366400252703246768412814425455683357081293990849769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082F01AtanP4 : Rat := ((527108128032712385276703025587668116768142496454711322839467538222510209311841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082F01AtanP5 : Rat := ((14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082F01AtanP6 : Rat := ((382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082F01AtanH6_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 6 0 = q11EdgeS000G010082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082F01AtanH5_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 5 1 = q11EdgeS000G010082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26944797761481109689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH6)) = q11EdgeS000G010082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 5 0 q11EdgeS000G010082F01AtanH6 q11EdgeS000G010082F01AtanH5 q11EdgeS000G010082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_809b44b68560c3f3 : q11EdgeS000G010082F01AtanH4 = N3.frac (13297941512581067591780735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanH4_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 4 2 = q11EdgeS000G010082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH4 = N3.frac (13297941512581067591780735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_809b44b68560c3f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26944797761481109689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-26944797761481109689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH5) = N3.frac (-26944797761481109689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-26944797761481109689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297941512581067591780735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH5)) = N3.frac (13297941512581067591780735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297941512581067591780735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297941512581067591780735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH5)) = q11EdgeS000G010082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 4 1 q11EdgeS000G010082F01AtanH5 q11EdgeS000G010082F01AtanH4 q11EdgeS000G010082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_855d45ecf14e1a5b : q11EdgeS000G010082F01AtanH3 = N3.frac (16076239324816276154962401578885543090925968607191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanH3_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 3 3 = q11EdgeS000G010082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH3 = N3.frac (16076239324816276154962401578885543090925968607191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_855d45ecf14e1a5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH4 = N3.frac (13297941512581067591780735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_809b44b68560c3f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26944797761481109689 : Int) * (13297941512581067591780735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-39812260522277896875940141938589327041337935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH4) = N3.frac (-39812260522277896875940141938589327041337935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-39812260522277896875940141938589327041337935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076239324816276154962401578885543090925968607191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH4)) = N3.frac (16076239324816276154962401578885543090925968607191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076239324816276154962401578885543090925968607191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076239324816276154962401578885543090925968607191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH4)) = q11EdgeS000G010082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 3 2 q11EdgeS000G010082F01AtanH4 q11EdgeS000G010082F01AtanH3 q11EdgeS000G010082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db10c3be152b4b8c : q11EdgeS000G010082F01AtanH2 = N3.frac (136045058132848731656994015354526200768100350250467925436179787597405854757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanH2_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 2 4 = q11EdgeS000G010082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH2 = N3.frac (136045058132848731656994015354526200768100350250467925436179787597405854757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db10c3be152b4b8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH3 = N3.frac (16076239324816276154962401578885543090925968607191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_855d45ecf14e1a5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-26944797761481109689 : Int) * (16076239324816276154962401578885543090925968607191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-433171017372344183978440535704990123181961790946867836777980425173599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH3) = N3.frac (-433171017372344183978440535704990123181961790946867836777980425173599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-433171017372344183978440535704990123181961790946867836777980425173599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136045058132848731656994015354526200768100350250467925436179787597405854757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH3)) = N3.frac (136045058132848731656994015354526200768100350250467925436179787597405854757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136045058132848731656994015354526200768100350250467925436179787597405854757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136045058132848731656994015354526200768100350250467925436179787597405854757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH3)) = q11EdgeS000G010082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 2 3 q11EdgeS000G010082F01AtanH3 q11EdgeS000G010082F01AtanH2 q11EdgeS000G010082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19f3cf57a36f87c0 : q11EdgeS000G010082F01AtanH1 = N3.frac (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanH1_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 1 5 = q11EdgeS000G010082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH1 = N3.frac (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19f3cf57a36f87c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH2 = N3.frac (136045058132848731656994015354526200768100350250467925436179787597405854757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db10c3be152b4b8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-26944797761481109689 : Int) * (136045058132848731656994015354526200768100350250467925436179787597405854757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-3665706577838549940911343938886578041074224122846016267124885784959112491623778787065919440573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH2) = N3.frac (-3665706577838549940911343938886578041074224122846016267124885784959112491623778787065919440573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-3665706577838549940911343938886578041074224122846016267124885784959112491623778787065919440573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH2)) = N3.frac (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH2)) = q11EdgeS000G010082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 1 4 q11EdgeS000G010082F01AtanH2 q11EdgeS000G010082F01AtanH1 q11EdgeS000G010082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f15c4e5030a39a30 : q11EdgeS000G010082F01AtanH0 = N3.frac (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanH0_exact : hsum (-q11EdgeS000G010082F01AtanDown ^ 2) 0 6 = q11EdgeS000G010082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge8 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (-26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F01AtanH0 = N3.frac (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f15c4e5030a39a30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F01AtanH1 = N3.frac (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19f3cf57a36f87c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-26944797761481109689 : Int) * (822344011709816866072260622843460904387918018434942778380809644354199717088071740422479205712260041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-7385964361962022982129535748427976929941924089990377624095030165800611359834986167625040358929703487418586884270879083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH1) = N3.frac (-7385964361962022982129535748427976929941924089990377624095030165800611359834986167625040358929703487418586884270879083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-7385964361962022982129535748427976929941924089990377624095030165800611359834986167625040358929703487418586884270879083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH1)) = N3.frac (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F01AtanDown ^ 2)) * q11EdgeS000G010082F01AtanH1)) = q11EdgeS000G010082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F01AtanDown ^ 2) 0 5 q11EdgeS000G010082F01AtanH1 q11EdgeS000G010082F01AtanH0 q11EdgeS000G010082F01AtanH1_exact hBridge33
theorem q11EdgeS000G010082F01AtanP0_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f112fdea0b2e18c4 : q11EdgeS000G010082F01AtanP1 = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP1_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP1 = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f112fdea0b2e18c4
  have hBridge2 : q11EdgeS000G010082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP0 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26944797761481109689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (26944797761481109689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP0 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 0 q11EdgeS000G010082F01AtanP0 q11EdgeS000G010082F01AtanP1 q11EdgeS000G010082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2dab68bf13d535ac : q11EdgeS000G010082F01AtanP2 = N3.frac (726022126407117419663156679190849676721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP2_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP2 = N3.frac (726022126407117419663156679190849676721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dab68bf13d535ac
  have hBridge2 : q11EdgeS000G010082F01AtanP1 = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f112fdea0b2e18c4
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26944797761481109689 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (726022126407117419663156679190849676721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP1 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (726022126407117419663156679190849676721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726022126407117419663156679190849676721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (726022126407117419663156679190849676721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP1 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 1 q11EdgeS000G010082F01AtanP1 q11EdgeS000G010082F01AtanP2 q11EdgeS000G010082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30c8475bec328dd0 : q11EdgeS000G010082F01AtanP3 = N3.frac (19562519366400252703246768412814425455683357081293990849769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP3_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP3 = N3.frac (19562519366400252703246768412814425455683357081293990849769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30c8475bec328dd0
  have hBridge2 : q11EdgeS000G010082F01AtanP2 = N3.frac (726022126407117419663156679190849676721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2dab68bf13d535ac
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726022126407117419663156679190849676721 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19562519366400252703246768412814425455683357081293990849769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP2 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (19562519366400252703246768412814425455683357081293990849769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19562519366400252703246768412814425455683357081293990849769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19562519366400252703246768412814425455683357081293990849769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP2 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 2 q11EdgeS000G010082F01AtanP2 q11EdgeS000G010082F01AtanP3 q11EdgeS000G010082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_156630b1b088bda0 : q11EdgeS000G010082F01AtanP4 = N3.frac (527108128032712385276703025587668116768142496454711322839467538222510209311841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP4_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP4 = N3.frac (527108128032712385276703025587668116768142496454711322839467538222510209311841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_156630b1b088bda0
  have hBridge2 : q11EdgeS000G010082F01AtanP3 = N3.frac (19562519366400252703246768412814425455683357081293990849769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30c8475bec328dd0
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19562519366400252703246768412814425455683357081293990849769 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (527108128032712385276703025587668116768142496454711322839467538222510209311841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP3 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (527108128032712385276703025587668116768142496454711322839467538222510209311841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527108128032712385276703025587668116768142496454711322839467538222510209311841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (527108128032712385276703025587668116768142496454711322839467538222510209311841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP3 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 3 q11EdgeS000G010082F01AtanP3 q11EdgeS000G010082F01AtanP4 q11EdgeS000G010082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e833190fce7ec548 : q11EdgeS000G010082F01AtanP5 = N3.frac (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP5_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP5 = N3.frac (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e833190fce7ec548
  have hBridge2 : q11EdgeS000G010082F01AtanP4 = N3.frac (527108128032712385276703025587668116768142496454711322839467538222510209311841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_156630b1b088bda0
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527108128032712385276703025587668116768142496454711322839467538222510209311841 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP4 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP4 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 4 q11EdgeS000G010082F01AtanP4 q11EdgeS000G010082F01AtanP5 q11EdgeS000G010082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0991f8f6e294d5f : q11EdgeS000G010082F01AtanP6 = N3.frac (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanP6_exact : (q11EdgeS000G010082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G010082F01AtanP6 = N3.frac (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0991f8f6e294d5f
  have hBridge2 : q11EdgeS000G010082F01AtanP5 = N3.frac (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e833190fce7ec548
  have hBridge3 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5190837867 : Int) * (5190837867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (26944797761481109689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F01AtanDown ^ 2) = (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanDown) := pow_two q11EdgeS000G010082F01AtanDown
  have hBridge10 : (q11EdgeS000G010082F01AtanDown ^ 2) = N3.frac (26944797761481109689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14202821908274326841107867486823448353491174544495392811123242853446149831905162227189345727527449 : Int) * (26944797761481109689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F01AtanP5 * (q11EdgeS000G010082F01AtanDown ^ 2)) = N3.frac (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F01AtanP5 * (q11EdgeS000G010082F01AtanDown ^ 2)) = q11EdgeS000G010082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F01AtanDown ^ 2) 5 q11EdgeS000G010082F01AtanP5 q11EdgeS000G010082F01AtanP6 q11EdgeS000G010082F01AtanP5_exact hBridge19
def q11EdgeS000G010082F01AtanSeries : QI := ⟨((81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Rat) / (5005 * 2 ^ 520)), ((81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082F01AtanShifted : QI := ⟨((81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Rat) / (5005 * 2 ^ 520)), ((81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082F01AtanPositive : QI := ⟨((513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G010082F01AtanValue : QI := ⟨((1721918026875 : Rat) / 1099511627776), ((1721918026877 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e7a953540e1b289c : q11EdgeS000G010082F01AtanSeries.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0c206589d0cca1d : q11EdgeS000G010082F01AtanSeries.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanSeries_exact : atser q11EdgeS000G010082F01AtanRatio = q11EdgeS000G010082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082F01AtanRatio q11EdgeS000G010082F01AtanDown q11EdgeS000G010082F01AtanUp q11EdgeS000G010082F01AtanH0 q11EdgeS000G010082F01AtanP6 q11EdgeS000G010082F01AtanSeries
    q11EdgeS000G010082F01AtanDown_exact q11EdgeS000G010082F01AtanUp_exact q11EdgeS000G010082F01AtanH0_exact q11EdgeS000G010082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01AtanDown = N3.frac (5190837867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082F01AtanUp = N3.frac (1297709467) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G010082F01AtanH0 = N3.frac (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f15c4e5030a39a30
  have hBridge7 : q11EdgeS000G010082F01AtanP6 = N3.frac (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0991f8f6e294d5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5190837867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5190837867 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5190837867 : Int) * (994158817099097844994546751685411143640006788315161062062179757237983533865124024946245835972494135399335302622623514070677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (5160517233609924185335789687150478235870323452923391171156299792431792258309562659342425524857093328466294855483418547722677485925959 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) = N3.frac (5160517233609924185335789687150478235870323452923391171156299792431792258309562659342425524857093328466294855483418547722677485925959) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5190837867 : Int) * (382692163960784944473277718531654906739486977235035356141315945029887408234681691267388550958754137348325898727353361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) = N3.frac (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat)) = N3.frac (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5160517233609924185335789687150478235870323452923391171156299792431792258309562659342425524857093328466294855483418547722677485925959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) - ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat))) = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5160517233609924185335789687150478235870323452923391171156299792431792258309562659342425524857093328466294855483418547722677485925959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1986492976091815192815382350961481928079682505584988485742173810672030005411073345722363712518960131290609044170752934968520987 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (81102872841604852818263365445481348548042171413902756728939869650265557762357475442917702069625092235367402588342448361210452620779653396462030801141388876187 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) + ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat))) = N3.frac (81102872841604852818263365445481348548042171413902756728939869650265557762357475442917702069625092235367402588342448361210452620779653396462030801141388876187) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1297709467 : Int) * 1099511627776 - (5190837867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082F01AtanUp - q11EdgeS000G010082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((81102872841604852818263365445481348548042171413902756728939869650265557762357475442917702069625092235367402588342448361210452620779653396462030801141388876187 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) + ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F01AtanUp - q11EdgeS000G010082F01AtanDown)) = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082F01AtanSeries.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7a953540e1b289c
  have hBridge52 : q11EdgeS000G010082F01AtanSeries.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0c206589d0cca1d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) - ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat))) = q11EdgeS000G010082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanH0) + ((q11EdgeS000G010082F01AtanDown * q11EdgeS000G010082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F01AtanUp - q11EdgeS000G010082F01AtanDown)) = q11EdgeS000G010082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b392e202e9cc5fa : q11EdgeS000G010082F01AtanShifted.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ed33f8ee433813f : q11EdgeS000G010082F01AtanShifted.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanShifted_exact : atanS q11EdgeS000G010082F01AtanReduced = q11EdgeS000G010082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082F01AtanReduced q11EdgeS000G010082F01AtanRatio q11EdgeS000G010082F01AtanIndex q11EdgeS000G010082F01AtanSeries q11EdgeS000G010082F01AtanShifted
    q11EdgeS000G010082F01AtanIndex_exact q11EdgeS000G010082F01AtanRatio_exact q11EdgeS000G010082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01AtanSeries.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7a953540e1b289c
  have hBridge5 : q11EdgeS000G010082F01AtanSeries.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0c206589d0cca1d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082F01AtanSeries.lo) = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082F01AtanSeries.hi) = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082F01AtanShifted.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b392e202e9cc5fa
  have hBridge17 : q11EdgeS000G010082F01AtanShifted.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ed33f8ee433813f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082F01AtanSeries.lo) = q11EdgeS000G010082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082F01AtanSeries.hi) = q11EdgeS000G010082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eabfb74011c91360 : q11EdgeS000G010082F01AtanPositive.lo = N3.frac (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49771845d9eb64b2 : q11EdgeS000G010082F01AtanPositive.hi = N3.frac (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F01AtanPositive_exact : atanP q11EdgeS000G010082F01AtanMagnitude = q11EdgeS000G010082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082F01AtanMagnitude q11EdgeS000G010082F01AtanReduced q11EdgeS000G010082F01AtanShifted q11EdgeS000G010082F01AtanPositive
    q11EdgeS000G010082F01AtanReduced_exact q11EdgeS000G010082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01AtanMagnitude = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (19532437740396909654421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19440224329546909654420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082F01AtanShifted.lo = N3.frac (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b392e202e9cc5fa
  have hBridge24 : q11EdgeS000G010082F01AtanShifted.hi = N3.frac (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ed33f8ee433813f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (81102872857229204312594906563546242683156968774174490432978050260315638345282460995710628998327224281200179903997382151473092768371370514736868669099371207067 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F01AtanShifted.hi) = N3.frac (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (81102872841604852818263365443951748956451473715434912318699528565644202233057034308896228235407629131200876112136228302570853319685884432450551041215627716197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F01AtanShifted.lo) = N3.frac (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082F01AtanPositive.lo = N3.frac (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eabfb74011c91360
  have hBridge46 : q11EdgeS000G010082F01AtanPositive.hi = N3.frac (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49771845d9eb64b2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F01AtanShifted.hi) = q11EdgeS000G010082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F01AtanShifted.lo) = q11EdgeS000G010082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082F01AtanValue_exact : atanI q11EdgeS000G010082F01AtanArgument = q11EdgeS000G010082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082F01AtanArgument q11EdgeS000G010082F01AtanMagnitude q11EdgeS000G010082F01AtanPositive q11EdgeS000G010082F01AtanValue
    q11EdgeS000G010082F01AtanMagnitude_exact q11EdgeS000G010082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01AtanArgument = N3.frac (19532437740396909654421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (19532437740396909654421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532437740396909654421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F01AtanPositive.lo = N3.frac (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eabfb74011c91360
  have hBridge10 : q11EdgeS000G010082F01AtanPositive.hi = N3.frac (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49771845d9eb64b2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721918026875 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45326882724953926565813760010390881608162585525990601402853424228167515645869412345746856706568819424718837441194687864142333181384941017346731440598317048901416527748661248 rfl
  have hInt13 : (513150262762508132615873551602371987956542876993915277713649728472789809556656381928964869692418047112770366193642662098947625188581038755000136968910613792924638180055718673 : Int) * 1099511627776 < ((1721918026875 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 282339517125449874622506528642051793528723283282920184024424041718255477374238510598068479535254186706084919639974075243880314198858186827291454171098220551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G010082F01AtanPositive.lo) = N3.frac (1721918026875) 1099511627776 := root129_rdn_cert (1721918026875 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721918026877 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45326884526319009932987620114766648683002090223660845433899294031544834170603198590378811820603103467005004728184550016678097292863558760844947718030811327319828135344603135 rfl
  have hInt17 : (513150262762806143472124835664604553794124826777378670176291679669226015326143260337775933646679498195041614654329109318186968060151080226833858253829021194897882513875920111 : Int) * 1099511627776 ≤ (1721918026877 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282339515324084791255332668537676026453883778585249939993378171914878158849504724353436524421219902663798752352984213091344550087379569083793237893665726272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G010082F01AtanPositive.hi) = N3.frac (1721918026877) 1099511627776 := root129_rup_cert (1721918026877 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082F01AtanValue.lo = N3.frac (1721918026875) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082F01AtanValue.hi = N3.frac (1721918026877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721918026875 : Int) * 1099511627776 = (1721918026875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082F01AtanPositive.lo) = q11EdgeS000G010082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721918026877 : Int) * 1099511627776 = (1721918026877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082F01AtanPositive.hi) = q11EdgeS000G010082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082F01 : EV := ⟨⟨((794519422453 : Rat) / 549755813888), ((1589038844911 : Rat) / 1099511627776)⟩, ⟨((2996355950955 : Rat) / 2199023255552), ((2996355950957 : Rat) / 2199023255552)⟩, ⟨((1721918026875 : Rat) / 1099511627776), ((1721918026877 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082F01AtU_exact : edge q11EdgeS000G010082F01U q11EdgeS000G010082Y = q11EdgeS000G010082F01 := by
  refine q11Edge082_exact q11EdgeS000G010082F01U q11EdgeS000G010082Y q11EdgeS000G010082F01LogArgument q11EdgeS000G010082F01AtanArgument q11EdgeS000G010082F01LogValue q11EdgeS000G010082F01AtanValue q11EdgeS000G010082F01
    q11EdgeS000G010082F01LogArgument_exact q11EdgeS000G010082F01AtanArgument_exact q11EdgeS000G010082F01LogValue_exact q11EdgeS000G010082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F01U = N3.frac (19532437740396909654421) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (19532437740396909654421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532437740396909654421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082F01LogValue.lo = N3.frac (2996355950955) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082F01LogValue.hi = N3.frac (2996355950957) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996355950955 : Int) * (2199023255552 : Int) = (2996355950955 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) = N3.frac (2996355950955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996355950957 : Int) * (2199023255552 : Int) = (2996355950957 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) = N3.frac (2996355950957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082F01AtanValue.lo = N3.frac (1721918026875) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082F01AtanValue.hi = N3.frac (1721918026877) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996355950955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797332695403 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) - (1 : Rat)) = N3.frac (797332695403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532437740396909654421 : Int) * (797332695403 : Int) * (10995829421420319227222467543040000 : Int) = (15573851231341950753810969185326663 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) - (1 : Rat))) = N3.frac (15573851231341950753810969185326663) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1721918026875 : Int) * (8590491735484624396267552768 : Int) = (248099897597258932177734375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.lo) = N3.frac (248099897597258932177734375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15573851231341950753810969185326663 : Int) * 8590491735484624396267552768 + (248099897597258932177734375 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (15891419100266442186998469185326663 : Int) * 10995829421420319227222467543040000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.lo)) = N3.frac (15891419100266442186998469185326663) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996355950957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797332695405 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) - (1 : Rat)) = N3.frac (797332695405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532437740396909654421 : Int) * (797332695405 : Int) * (2199165884284063845444493508608000 : Int) = (3114770246276203125858352600927101 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) - (1 : Rat))) = N3.frac (3114770246276203125858352600927101) (2199165884284063845444493508608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1721918026877 : Int) * (8590491735484624396267552768 : Int) = (248099897597547099086640625 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.hi) = N3.frac (248099897597547099086640625) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3114770246276203125858352600927101 : Int) * 8590491735484624396267552768 + (248099897597547099086640625 : Int) * 2199165884284063845444493508608000) * (2199165884284063845444493508608000 : Int) = (3178283820061175183224532600927101 : Int) * 2199165884284063845444493508608000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.hi)) = N3.frac (3178283820061175183224532600927101) (2199165884284063845444493508608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1589038844906 : Int) * 10995829421420319227222467543040000 ≤ (15891419100266442186998469185326663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7418845591511862295338409669951488 rfl
  have hInt80 : (15891419100266442186998469185326663 : Int) * 1099511627776 < ((1589038844906 : Int)+1) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576983829908456931884057873088511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.lo))) = N3.frac (1589038844906) 1099511627776 := root129_rdn_cert (1589038844906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199165884284063845444493508608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1589038844911 : Int)-1) * 2199165884284063845444493508608000 < (3178283820061175183224532600927101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358674320890158103686365237477375 rfl
  have hInt84 : (3178283820061175183224532600927101 : Int) * 1099511627776 ≤ (1589038844911 : Int) * 2199165884284063845444493508608000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840491563393905741758128271130624 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.hi))) = N3.frac (1589038844911) 1099511627776 := root129_rup_cert (1589038844911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082F01.g.lo = N3.frac (794519422453) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1589038844906 : Int) * 549755813888 = (794519422453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.lo))) = q11EdgeS000G010082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082F01.g.hi = N3.frac (1589038844911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1589038844911 : Int) * 1099511627776 = (1589038844911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F01AtanValue.hi))) = q11EdgeS000G010082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082F01.l.lo = N3.frac (2996355950955) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996355950955 : Int) * 2199023255552 = (2996355950955 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.lo) = q11EdgeS000G010082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082F01.l.hi = N3.frac (2996355950957) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996355950957 : Int) * 2199023255552 = (2996355950957 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F01LogValue.hi) = q11EdgeS000G010082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082F01.a.lo = N3.frac (1721918026875) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721918026875 : Int) * 1099511627776 = (1721918026875 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082F01AtanValue.lo = q11EdgeS000G010082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082F01.a.hi = N3.frac (1721918026877) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721918026877 : Int) * 1099511627776 = (1721918026877 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082F01AtanValue.hi = q11EdgeS000G010082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082F01_exact : edge (q11EdgeS000G010082X + frequencyEdge 1) q11EdgeS000G010082Y = q11EdgeS000G010082F01 := by
  rw [q11EdgeS000G010082F01U_exact]
  exact q11EdgeS000G010082F01AtU_exact

end Li2Lean.P0.Q11Data
end
