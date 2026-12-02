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
def q11EdgeS000G010082F00U : Rat := ((14532113440206578009421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082F00LogArgument : Rat := ((211190824352173254631995895910456342764755241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082F00AtanArgument : Rat := ((14532113440206578009421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082F00U_exact : q11EdgeS000G010082X + frequencyEdge 0 = q11EdgeS000G010082F00U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 2 + (1 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (14532113440206578009421 : Int) * 5000324300190331645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G010082X + frequencyEdge 0) = N3.frac (14532113440206578009421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082F00U = N3.frac (14532113440206578009421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532113440206578009421 : Int) * 5000324300190331645000 = (14532113440206578009421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X + frequencyEdge 0) = q11EdgeS000G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082F00LogArgument_exact : q11EdgeS000G010082F00U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082F00LogArgument := by
  have hBridge1 : q11EdgeS000G010082F00U = N3.frac (14532113440206578009421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532113440206578009421 : Int) * (14532113440206578009421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (211182321039032663734273395910456342764755241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082F00U * q11EdgeS000G010082F00U) = N3.frac (211182321039032663734273395910456342764755241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00U ^ 2) = (q11EdgeS000G010082F00U * q11EdgeS000G010082F00U) := pow_two q11EdgeS000G010082F00U
  have hBridge8 : (q11EdgeS000G010082F00U ^ 2) = N3.frac (211182321039032663734273395910456342764755241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211182321039032663734273395910456342764755241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082F00U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082F00LogArgument = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 = (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082F00U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082F00AtanArgument_exact : q11EdgeS000G010082F00U / q11EdgeS000G010082Y = q11EdgeS000G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G010082F00U = N3.frac (14532113440206578009421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532113440206578009421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (14532113440206578009421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082F00U / q11EdgeS000G010082Y) = N3.frac (14532113440206578009421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082F00AtanArgument = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532113440206578009421 : Int) * 92213410850000000000 = (14532113440206578009421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082F00U / q11EdgeS000G010082Y) = q11EdgeS000G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082F00LogK : Int := 3
def q11EdgeS000G010082F00LogDown : Rat := ((72555202533 : Rat) / 68719476736)
def q11EdgeS000G010082F00LogUp : Rat := ((1160883240529 : Rat) / 1099511627776)
def q11EdgeS000G010082F00LogY : Rat := ((3835725797 : Rat) / 141274679269)
theorem q11EdgeS000G010082F00LogK_exact : logRed q11EdgeS000G010082F00LogArgument = q11EdgeS000G010082F00LogK := by
  have hBridge1 : q11EdgeS000G010082F00LogArgument = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1965158143844614116669761399667190611238361 : Int) * 211190824352173254631995895910456342764755241 + (-16598781470213042327872988260636819283096563 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082F00LogArgument.num = (211190824352173254631995895910456342764755241 : Int) ∧ q11EdgeS000G010082F00LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (1965158143844614116669761399667190611238361) (-16598781470213042327872988260636819283096563) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211190824352173254631995895910456342764755241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211190824352173254631995895910456342764755241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211190824352173254631995895910456342764755241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200025944856591439193129385080707248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211190824352173254631995895910456342764755241 : Int) * 1 * (200025944856591439193129385080707248200000000 : Int) = (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082F00LogArgument / pow2z (3 : Int)) = N3.frac (211190824352173254631995895910456342764755241) (200025944856591439193129385080707248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200025944856591439193129385080707248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200025944856591439193129385080707248199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211190824352173254631995895910456342764755241 : Int) * 3 ≤ (4 : Int) * 200025944856591439193129385080707248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166531306369845992876529852591459964505734277 rfl
  have hBridge42 : (q11EdgeS000G010082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200025944856591439193129385080707248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200025944856591439193129385080707248199999999 rfl
  have hInt45 : (2 : Int) * 200025944856591439193129385080707248200000000 ≤ (211190824352173254631995895910456342764755241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233520583343336885509728917569954531894265723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211190824352173254631995895910456342764755241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G010082F00LogDown_exact : rdn (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK) = q11EdgeS000G010082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogArgument = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200025944856591439193129385080707248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211190824352173254631995895910456342764755241 : Int) * 1 * (200025944856591439193129385080707248200000000 : Int) = (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK) = N3.frac (211190824352173254631995895910456342764755241) (200025944856591439193129385080707248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200025944856591439193129385080707248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160883240528 : Int) * 200025944856591439193129385080707248200000000 ≤ (211190824352173254631995895910456342764755241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18411712534233178585907867746240224537174016 rfl
  have hInt18 : (211190824352173254631995895910456342764755241 : Int) * 1099511627776 < ((1160883240528 : Int)+1) * 200025944856591439193129385080707248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181614232322358260607221517334467023662825983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK)) = N3.frac (1160883240528) 1099511627776 := root129_rdn_cert (1160883240528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F00LogDown = N3.frac (72555202533) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160883240528 : Int) * 68719476736 = (72555202533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK)) = q11EdgeS000G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F00LogUp_exact : rup (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK) = q11EdgeS000G010082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogArgument = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200025944856591439193129385080707248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211190824352173254631995895910456342764755241 : Int) * 1 * (200025944856591439193129385080707248200000000 : Int) = (211190824352173254631995895910456342764755241 : Int) * 25003243107073929899141173135088406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK) = N3.frac (211190824352173254631995895910456342764755241) (200025944856591439193129385080707248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200025944856591439193129385080707248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160883240529 : Int)-1) * 200025944856591439193129385080707248200000000 < (211190824352173254631995895910456342764755241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18411712534233178585907867746240224537174015 rfl
  have hInt18 : (211190824352173254631995895910456342764755241 : Int) * 1099511627776 ≤ (1160883240529 : Int) * 200025944856591439193129385080707248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181614232322358260607221517334467023662825984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK)) = N3.frac (1160883240529) 1099511627776 := root129_rup_cert (1160883240529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082F00LogUp = N3.frac (1160883240529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160883240529 : Int) * 1099511627776 = (1160883240529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082F00LogArgument / pow2z q11EdgeS000G010082F00LogK)) = q11EdgeS000G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082F00LogY_exact : logCoordinate q11EdgeS000G010082F00LogDown = q11EdgeS000G010082F00LogY := by
  have hBridge1 : q11EdgeS000G010082F00LogDown = N3.frac (72555202533) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((72555202533 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (3835725797 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082F00LogDown - (1 : Rat)) = N3.frac (3835725797) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((72555202533 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (141274679269 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082F00LogDown + (1 : Rat)) = N3.frac (141274679269) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3835725797 : Int) * 68719476736 * (141274679269 : Int) = (3835725797 : Int) * 68719476736 * (141274679269 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082F00LogDown - (1 : Rat)) / (q11EdgeS000G010082F00LogDown + (1 : Rat))) = N3.frac (3835725797) (141274679269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082F00LogDown = ((q11EdgeS000G010082F00LogDown - (1 : Rat)) / (q11EdgeS000G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082F00LogDown = N3.frac (3835725797) (141274679269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt23 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3835725797 : Int) * 141274679269 = (3835725797 : Int) * 141274679269 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082F00LogDown = q11EdgeS000G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082F00LogH0 : Rat := ((10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108 : Rat) / 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465)
def q11EdgeS000G010082F00LogH1 : Rat := ((183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027 : Rat) / 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065)
def q11EdgeS000G010082F00LogH2 : Rat := ((5512491879577134726627794458384183738780947056920940078406399197543008 : Rat) / 27547945745646497994959703324204218746668420123174699254474442405307665)
def q11EdgeS000G010082F00LogH3 : Rat := ((39458593187968602271896733482771374579608352255 : Rat) / 276051781777717313796028843063876457224315716453)
def q11EdgeS000G010082F00LogH4 : Rat := ((219676300159654943684852 : Rat) / 1975894965253323019061739)
def q11EdgeS000G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F00LogP1 : Rat := ((14712792389771285209 : Rat) / 19958535002558818374361)
def q11EdgeS000G010082F00LogP2 : Rat := ((216466259904511845627041829475622173681 : Rat) / 398343119448365532173201793742967470742158321)
def q11EdgeS000G010082F00LogP3 : Rat := ((3184823141365354973613783700190998471472300522541584384329 : Rat) / 7950345092538671860017230396595734126022632070180288385129709207881)
def q11EdgeS000G010082F00LogP4 : Rat := ((46857641677047672706284187005845276803870904348358739511996257195039329089761 : Rat) / 158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041)
def q11EdgeS000G010082F00LogP5 : Rat := ((689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049 : Rat) / 3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801)
def q11EdgeS000G010082F00LogP6 : Rat := ((10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241 : Rat) / 63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161)
theorem q11EdgeS000G010082F00LogH6_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 6 0 = q11EdgeS000G010082F00LogH6 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082F00LogH5_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 5 1 = q11EdgeS000G010082F00LogH5 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19958535002558818374361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH6)) = q11EdgeS000G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 5 0 q11EdgeS000G010082F00LogH6 q11EdgeS000G010082F00LogH5 q11EdgeS000G010082F00LogH6_exact hBridge32
theorem q11EdgeS000G010082F00LogH4_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 4 2 = q11EdgeS000G010082F00LogH4 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH4 = N3.frac (219676300159654943684852) (1975894965253323019061739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219543885028147002117971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (1 : Int) * (219543885028147002117971 : Int) = (14712792389771285209 : Int) * 19958535002558818374361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH5) = N3.frac (14712792389771285209) (219543885028147002117971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219543885028147002117971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1975894965253323019061739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219543885028147002117971 + (14712792389771285209 : Int) * 9) * (1975894965253323019061739 : Int) = (219676300159654943684852 : Int) * 9 * 219543885028147002117971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH5)) = N3.frac (219676300159654943684852) (1975894965253323019061739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1975894965253323019061739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1975894965253323019061739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219676300159654943684852 : Int) * 1975894965253323019061739 = (219676300159654943684852 : Int) * 1975894965253323019061739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH5)) = q11EdgeS000G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 4 1 q11EdgeS000G010082F00LogH5 q11EdgeS000G010082F00LogH4 q11EdgeS000G010082F00LogH5_exact hBridge32
theorem q11EdgeS000G010082F00LogH3_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 3 3 = q11EdgeS000G010082F00LogH3 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH3 = N3.frac (39458593187968602271896733482771374579608352255) (276051781777717313796028843063876457224315716453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH4 = N3.frac (219676300159654943684852) (1975894965253323019061739) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1975894965253323019061739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39435968825388187685146977580553779603473673779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (219676300159654943684852 : Int) * (39435968825388187685146977580553779603473673779 : Int) = (3232051797202083821393700316799282304954068 : Int) * 19958535002558818374361 * 1975894965253323019061739 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH4) = N3.frac (3232051797202083821393700316799282304954068) (39435968825388187685146977580553779603473673779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39435968825388187685146977580553779603473673779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276051781777717313796028843063876457224315716453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39435968825388187685146977580553779603473673779 + (3232051797202083821393700316799282304954068 : Int) * 7) * (276051781777717313796028843063876457224315716453 : Int) = (39458593187968602271896733482771374579608352255 : Int) * 7 * 39435968825388187685146977580553779603473673779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH4)) = N3.frac (39458593187968602271896733482771374579608352255) (276051781777717313796028843063876457224315716453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276051781777717313796028843063876457224315716453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276051781777717313796028843063876457224315716453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39458593187968602271896733482771374579608352255 : Int) * 276051781777717313796028843063876457224315716453 = (39458593187968602271896733482771374579608352255 : Int) * 276051781777717313796028843063876457224315716453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH4)) = q11EdgeS000G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 3 2 q11EdgeS000G010082F00LogH4 q11EdgeS000G010082F00LogH3 q11EdgeS000G010082F00LogH4_exact hBridge32
theorem q11EdgeS000G010082F00LogH2_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 2 4 = q11EdgeS000G010082F00LogH2 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH2 = N3.frac (5512491879577134726627794458384183738780947056920940078406399197543008) (27547945745646497994959703324204218746668420123174699254474442405307665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH3 = N3.frac (39458593187968602271896733482771374579608352255) (276051781777717313796028843063876457224315716453) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (276051781777717313796028843063876457224315716453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5509589149129299598991940664840843749333684024634939850894888481061533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (39458593187968602271896733482771374579608352255 : Int) * (5509589149129299598991940664840843749333684024634939850894888481061533 : Int) = (580546089567025527170758708667997889452606457200045502302143296295 : Int) * 19958535002558818374361 * 276051781777717313796028843063876457224315716453 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH3) = N3.frac (580546089567025527170758708667997889452606457200045502302143296295) (5509589149129299598991940664840843749333684024634939850894888481061533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5509589149129299598991940664840843749333684024634939850894888481061533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27547945745646497994959703324204218746668420123174699254474442405307665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5509589149129299598991940664840843749333684024634939850894888481061533 + (580546089567025527170758708667997889452606457200045502302143296295 : Int) * 5) * (27547945745646497994959703324204218746668420123174699254474442405307665 : Int) = (5512491879577134726627794458384183738780947056920940078406399197543008 : Int) * 5 * 5509589149129299598991940664840843749333684024634939850894888481061533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH3)) = N3.frac (5512491879577134726627794458384183738780947056920940078406399197543008) (27547945745646497994959703324204218746668420123174699254474442405307665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27547945745646497994959703324204218746668420123174699254474442405307665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27547945745646497994959703324204218746668420123174699254474442405307665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5512491879577134726627794458384183738780947056920940078406399197543008 : Int) * 27547945745646497994959703324204218746668420123174699254474442405307665 = (5512491879577134726627794458384183738780947056920940078406399197543008 : Int) * 27547945745646497994959703324204218746668420123174699254474442405307665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH3)) = q11EdgeS000G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 2 3 q11EdgeS000G010082F00LogH3 q11EdgeS000G010082F00LogH2 q11EdgeS000G010082F00LogH3_exact hBridge32
theorem q11EdgeS000G010082F00LogH1_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 1 5 = q11EdgeS000G010082F00LogH1 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH1 = N3.frac (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027) (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH2 = N3.frac (5512491879577134726627794458384183738780947056920940078406399197543008) (27547945745646497994959703324204218746668420123174699254474442405307665) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27547945745646497994959703324204218746668420123174699254474442405307665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (5512491879577134726627794458384183738780947056920940078406399197543008 : Int) * (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) = (81104148574518475795807463132419472063957768954538421116317935527356631594580503211768672 : Int) * 19958535002558818374361 * 27547945745646497994959703324204218746668420123174699254474442405307665 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH2) = N3.frac (81104148574518475795807463132419472063957768954538421116317935527356631594580503211768672) (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 + (81104148574518475795807463132419472063957768954538421116317935527356631594580503211768672 : Int) * 3) * (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) = (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027 : Int) * 3 * 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH2)) = N3.frac (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027) (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027 : Int) * 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 = (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027 : Int) * 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH2)) = q11EdgeS000G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 1 4 q11EdgeS000G010082F00LogH2 q11EdgeS000G010082F00LogH1 q11EdgeS000G010082F00LogH2_exact hBridge32
theorem q11EdgeS000G010082F00LogH0_exact : hsum (q11EdgeS000G010082F00LogY ^ 2) 0 6 = q11EdgeS000G010082F00LogH0 := by
  have hBridge1 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt2 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge6 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge8 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082F00LogH0 = N3.frac (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108) (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082F00LogH1 = N3.frac (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027) (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065) := rfl
  have hInt19 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14712792389771285209 : Int) * (183353317286266824345693560922526313150324252162426096370843027495712886312176674514329361027 : Int) * (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) = (2697639291208706369100501748512487505156406210343606751706785330139082089831238914941035720004988318217546149643 : Int) * 19958535002558818374361 * 549816639413076917609693260378181681034780883180414673849180128680556589041746282033352777065 := rfl
  have hBridge23 : ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH1) = N3.frac (2697639291208706369100501748512487505156406210343606751706785330139082089831238914941035720004988318217546149643) (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 + (2697639291208706369100501748512487505156406210343606751706785330139082089831238914941035720004988318217546149643 : Int) * 1) * (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) = (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108 : Int) * 1 * 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH1)) = N3.frac (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108) (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108 : Int) * 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 = (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108 : Int) * 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082F00LogY ^ 2) * q11EdgeS000G010082F00LogH1)) = q11EdgeS000G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 0 5 q11EdgeS000G010082F00LogH1 q11EdgeS000G010082F00LogH0 q11EdgeS000G010082F00LogH1_exact hBridge32
theorem q11EdgeS000G010082F00LogP0_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F00LogP0 := by
  have hBridge1 : q11EdgeS000G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082F00LogP1_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F00LogP1 := by
  have hBridge1 : q11EdgeS000G010082F00LogP1 = N3.frac (14712792389771285209) (19958535002558818374361) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14712792389771285209 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 1 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP0 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14712792389771285209 : Int) * 19958535002558818374361 = (14712792389771285209 : Int) * 19958535002558818374361 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP0 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 0 q11EdgeS000G010082F00LogP0 q11EdgeS000G010082F00LogP1 q11EdgeS000G010082F00LogP0_exact hBridge19
theorem q11EdgeS000G010082F00LogP2_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F00LogP2 := by
  have hBridge1 : q11EdgeS000G010082F00LogP2 = N3.frac (216466259904511845627041829475622173681) (398343119448365532173201793742967470742158321) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP1 = N3.frac (14712792389771285209) (19958535002558818374361) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398343119448365532173201793742967470742158321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14712792389771285209 : Int) * (14712792389771285209 : Int) * (398343119448365532173201793742967470742158321 : Int) = (216466259904511845627041829475622173681 : Int) * 19958535002558818374361 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP1 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (216466259904511845627041829475622173681) (398343119448365532173201793742967470742158321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398343119448365532173201793742967470742158321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398343119448365532173201793742967470742158321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216466259904511845627041829475622173681 : Int) * 398343119448365532173201793742967470742158321 = (216466259904511845627041829475622173681 : Int) * 398343119448365532173201793742967470742158321 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP1 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 1 q11EdgeS000G010082F00LogP1 q11EdgeS000G010082F00LogP2 q11EdgeS000G010082F00LogP1_exact hBridge19
theorem q11EdgeS000G010082F00LogP3_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F00LogP3 := by
  have hBridge1 : q11EdgeS000G010082F00LogP3 = N3.frac (3184823141365354973613783700190998471472300522541584384329) (7950345092538671860017230396595734126022632070180288385129709207881) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP2 = N3.frac (216466259904511845627041829475622173681) (398343119448365532173201793742967470742158321) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (398343119448365532173201793742967470742158321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7950345092538671860017230396595734126022632070180288385129709207881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216466259904511845627041829475622173681 : Int) * (14712792389771285209 : Int) * (7950345092538671860017230396595734126022632070180288385129709207881 : Int) = (3184823141365354973613783700190998471472300522541584384329 : Int) * 398343119448365532173201793742967470742158321 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP2 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (3184823141365354973613783700190998471472300522541584384329) (7950345092538671860017230396595734126022632070180288385129709207881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7950345092538671860017230396595734126022632070180288385129709207881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7950345092538671860017230396595734126022632070180288385129709207881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3184823141365354973613783700190998471472300522541584384329 : Int) * 7950345092538671860017230396595734126022632070180288385129709207881 = (3184823141365354973613783700190998471472300522541584384329 : Int) * 7950345092538671860017230396595734126022632070180288385129709207881 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP2 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 2 q11EdgeS000G010082F00LogP2 q11EdgeS000G010082F00LogP3 q11EdgeS000G010082F00LogP2_exact hBridge19
theorem q11EdgeS000G010082F00LogP4_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F00LogP4 := by
  have hBridge1 : q11EdgeS000G010082F00LogP4 = N3.frac (46857641677047672706284187005845276803870904348358739511996257195039329089761) (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP3 = N3.frac (3184823141365354973613783700190998471472300522541584384329) (7950345092538671860017230396595734126022632070180288385129709207881) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (7950345092538671860017230396595734126022632070180288385129709207881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3184823141365354973613783700190998471472300522541584384329 : Int) * (14712792389771285209 : Int) * (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 : Int) = (46857641677047672706284187005845276803870904348358739511996257195039329089761 : Int) * 7950345092538671860017230396595734126022632070180288385129709207881 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP3 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (46857641677047672706284187005845276803870904348358739511996257195039329089761) (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46857641677047672706284187005845276803870904348358739511996257195039329089761 : Int) * 158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 = (46857641677047672706284187005845276803870904348358739511996257195039329089761 : Int) * 158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP3 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 3 q11EdgeS000G010082F00LogP3 q11EdgeS000G010082F00LogP4 q11EdgeS000G010082F00LogP3_exact hBridge19
theorem q11EdgeS000G010082F00LogP5_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F00LogP5 := by
  have hBridge1 : q11EdgeS000G010082F00LogP5 = N3.frac (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049) (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP4 = N3.frac (46857641677047672706284187005845276803870904348358739511996257195039329089761) (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46857641677047672706284187005845276803870904348358739511996257195039329089761 : Int) * (14712792389771285209 : Int) * (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 : Int) = (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049 : Int) * 158677240811854810276967751912895146041783804669672344545217930355138986736434713429539041 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP4 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049) (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049 : Int) * 3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 = (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049 : Int) * 3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP4 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 4 q11EdgeS000G010082F00LogP4 q11EdgeS000G010082F00LogP5 q11EdgeS000G010082F00LogP4_exact hBridge19
theorem q11EdgeS000G010082F00LogP6_exact : (q11EdgeS000G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F00LogP6 := by
  have hBridge1 : q11EdgeS000G010082F00LogP6 = N3.frac (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241) (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161) := rfl
  have hBridge2 : q11EdgeS000G010082F00LogP5 = N3.frac (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049) (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801) := rfl
  have hBridge3 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hInt4 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge8 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge10 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge9.trans hBridge8
  have hInt11 : (3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (689406753868696800937309843796883081859788545776415889803074986267147720825395601329245092645049 : Int) * (14712792389771285209 : Int) * (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 : Int) = (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241 : Int) * 3166965264852858885213499819914903422715228633600503845983259694888317927051473660641561597851716984009202927801 * 19958535002558818374361 := rfl
  have hBridge15 : (q11EdgeS000G010082F00LogP5 * (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241) (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241 : Int) * 63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 = (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241 : Int) * 63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 := rfl
  have hBridge19 : (q11EdgeS000G010082F00LogP5 * (q11EdgeS000G010082F00LogY ^ 2)) = q11EdgeS000G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00LogY ^ 2) 5 q11EdgeS000G010082F00LogP5 q11EdgeS000G010082F00LogP6 q11EdgeS000G010082F00LogP5_exact hBridge19
def q11EdgeS000G010082F00LogPositive : QI := ⟨((1173045076947 : Rat) / 549755813888), ((293261269237 : Rat) / 137438953472)⟩
theorem q11EdgeS000G010082F00LogPositive_exact : logPos q11EdgeS000G010082F00LogArgument q11EdgeS000G010082F00LogK = q11EdgeS000G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082F00LogArgument q11EdgeS000G010082F00LogK q11EdgeS000G010082F00LogDown q11EdgeS000G010082F00LogUp q11EdgeS000G010082F00LogY q11EdgeS000G010082F00LogH0 q11EdgeS000G010082F00LogP6 q11EdgeS000G010082F00LogPositive
    q11EdgeS000G010082F00LogDown_exact q11EdgeS000G010082F00LogUp_exact q11EdgeS000G010082F00LogY_exact q11EdgeS000G010082F00LogH0_exact q11EdgeS000G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00LogDown = N3.frac (72555202533) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G010082F00LogUp = N3.frac (1160883240529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F00LogY = N3.frac (3835725797) (141274679269) := rfl
  have hBridge7 : q11EdgeS000G010082F00LogH0 = N3.frac (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108) (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465) := rfl
  have hBridge8 : q11EdgeS000G010082F00LogP6 = N3.frac (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241) (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (72555202533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72555202532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (141274679269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141274679268 rfl
  have hInt15 : (0 : Int) * 141274679269 ≤ (3835725797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3835725797 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3835725797 : Int) * (10976232282006364743633877377753652847213423621636089433083701628118160699323187473037951972276204337910105690980108 : Int) * (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) = (42101817317955992165347754980984400137039028550198715584678259595223729558585510630598914340106865788165097465888910469446076 : Int) * 141274679269 * 10973534642715156037264776876005140359708267215425745826331994842788021617233356234123010936556199349591888144830465 := rfl
  have hBridge21 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0) = N3.frac (42101817317955992165347754980984400137039028550198715584678259595223729558585510630598914340106865788165097465888910469446076) (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (42101817317955992165347754980984400137039028550198715584678259595223729558585510630598914340106865788165097465888910469446076 : Int) * (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) = (84203634635911984330695509961968800274078057100397431169356519190447459117171021261197828680213731576330194931777820938892152 : Int) * 1 * 1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) = N3.frac (84203634635911984330695509961968800274078057100397431169356519190447459117171021261197828680213731576330194931777820938892152) (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8929688103442945008754564802088334636494944304922314269395837200586520930939010048715810571577001280538015428010718497721935690158867650618552309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3835725797 : Int) * (10143098441776287830422729706618124687480197202789420916418313363585256167324306360841684381062584284825021980780241 : Int) * (8929688103442945008754564802088334636494944304922314269395837200586520930939010048715810571577001280538015428010718497721935690158867650618552309 : Int) = (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 141274679269 * 63207987090453742821263164810790639293487705146186328160559578588007227330278102397040314823671668671569493039573814002979116472510161 := rfl
  have hBridge31 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) = N3.frac (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077) (8929688103442945008754564802088334636494944304922314269395837200586520930939010048715810571577001280538015428010718497721935690158867650618552309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (141274679269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3835725797 : Int) * (3835725797 : Int) * (19958535002558818374361 : Int) = (14712792389771285209 : Int) * 141274679269 * 141274679269 := rfl
  have hBridge36 : (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) = N3.frac (14712792389771285209) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082F00LogY ^ 2) = (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogY) := pow_two q11EdgeS000G010082F00LogY
  have hBridge38 : (q11EdgeS000G010082F00LogY ^ 2) = N3.frac (14712792389771285209) (19958535002558818374361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19958535002558818374361 - (14712792389771285209 : Int) * 1) * (19958535002558818374361 : Int) = (19943822210169047089152 : Int) * 1 * 19958535002558818374361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2)) = N3.frac (19943822210169047089152) (19958535002558818374361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8929688103442945008754564802088334636494944304922314269395837200586520930939010048715810571577001280538015428010718497721935690158867650618552309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19958535002558818374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8923105423544118633968135599315334332550543337016531611403150421694840020737062630459056819213263503733576631029966384829564749896323334603276288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19943822210169047089152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 19958535002558818374361 * (8923105423544118633968135599315334332550543337016531611403150421694840020737062630459056819213263503733576631029966384829564749896323334603276288 : Int) = (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 8929688103442945008754564802088334636494944304922314269395837200586520930939010048715810571577001280538015428010718497721935690158867650618552309 * (19943822210169047089152 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))) = N3.frac (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077) (8923105423544118633968135599315334332550543337016531611403150421694840020737062630459056819213263503733576631029966384829564749896323334603276288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8923105423544118633968135599315334332550543337016531611403150421694840020737062630459056819213263503733576631029966384829564749896323334603276288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * (4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 : Int) = (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 1 * 8923105423544118633968135599315334332550543337016531611403150421694840020737062630459056819213263503733576631029966384829564749896323334603276288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2)))) = N3.frac (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077) (4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G010082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G010082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G010082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160883240529 : Int) * 68719476736 - (72555202533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160883240528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (72555202533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1160883240528 : Int) = (1 : Int) * 1099511627776 * (72555202533 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) / q11EdgeS000G010082F00LogDown) = N3.frac (1) (1160883240528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((84203634635911984330695509961968800274078057100397431169356519190447459117171021261197828680213731576330194931777820938892152 : Int) * 4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 - (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085) * (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) = (25444580585282743572140863094320719449984169392858389428322898295638878158580733881528946451161666892340344000296037266507068483000112279145878659 : Int) * 1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 * 4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) = N3.frac (25444580585282743572140863094320719449984169392858389428322898295638878158580733881528946451161666892340344000296037266507068483000112279145878659) (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25444580585282743572140863094320719449984169392858389428322898295638878158580733881528946451161666892340344000296037266507068483000112279145878659 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) * (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Int) = (95327956748663218656802600198100456570775244434619222299920063052812453692244005013432977803985163078158119321352744361929242261110341396162401324498683465395987 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogK : Rat) * L2.lo)) = N3.frac (95327956748663218656802600198100456570775244434619222299920063052812453692244005013432977803985163078158119321352744361929242261110341396162401324498683465395987) (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((84203634635911984330695509961968800274078057100397431169356519190447459117171021261197828680213731576330194931777820938892152 : Int) * 4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 + (38906144354631809734049625750833382491530355337386622167797105411933807489859190373411639413373732812790132442770808591577077 : Int) * 1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085) * (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) = (25444580585282743580311153408793399494134590800533399751544272916490068813818126018035046024032096870756788277104521157192996295981982083377064829 : Int) * 1550282587096844176489870365188473986313112741267019970900167946127839831729681085104150043554556370507220403705047363255130085 * 4461552711772059316984067799657667166275271668508265805701575210847420010368531315229528409606631751866788315514983192414782374948161667301638144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) = N3.frac (25444580585282743580311153408793399494134590800533399751544272916490068813818126018035046024032096870756788277104521157192996295981982083377064829) (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160883240528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((25444580585282743580311153408793399494134590800533399751544272916490068813818126018035046024032096870756788277104521157192996295981982083377064829 : Int) * 1160883240528 + (1 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) * (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) = (25444580585686283762804439307146856784665746718555313135768682636392801723486402497574750470882528215662472834869186039967365729637243648183167869 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 * 1160883240528 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) / q11EdgeS000G010082F00LogDown)) = N3.frac (25444580585686283762804439307146856784665746718555313135768682636392801723486402497574750470882528215662472834869186039967365729637243648183167869) (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((25444580585686283762804439307146856784665746718555313135768682636392801723486402497574750470882528215662472834869186039967365729637243648183167869 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120) * (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Int) = (95327956748701703248483981930758302641973856522115892914622525718020700618904701501571438089456788281063719896189402627548361482418510863578015038536451917582573 : Int) * 468463034736066228283327118964055052458903525193367909598665397138979101088695788099100483008696333946012773129073235203552149369556975066672005120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) / q11EdgeS000G010082F00LogDown)) + ((q11EdgeS000G010082F00LogK : Rat) * L2.hi)) = N3.frac (95327956748701703248483981930758302641973856522115892914622525718020700618904701501571438089456788281063719896189402627548361482418510863578015038536451917582573) (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346090153894 : Int) * 44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 ≤ (95327956748663218656802600198100456570775244434619222299920063052812453692244005013432977803985163078158119321352744361929242261110341396162401324498683465395987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6143384862970675792464927730006046850536335272106937142954052160328644592448691383001274115918274712427400458579465493837197557701207772397844206518234788134912 rfl
  have hInt114 : (95327956748663218656802600198100456570775244434619222299920063052812453692244005013432977803985163078158119321352744361929242261110341396162401324498683465395987 : Int) * 1099511627776 < ((2346090153894 : Int)+1) * 44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38532731578380855072567947232233700431387294983913409460312224880055562283228015703476051610466492242568019342090513144196874304477306237714155793481765211865087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogK : Rat) * L2.lo))) = N3.frac (2346090153894) 1099511627776 := root129_rdn_cert (2346090153894 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346090153896 : Int)-1) * 44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 < (95327956748701703248483981930758302641973856522115892914622525718020700618904701501571438089456788281063719896189402627548361482418510863578015038536451917582573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3781524465509882554891645369398667284066349568097833478674675471996125431777128845760219096456680662967415605032238303758120940527120401981616612771434120347647 rfl
  have hInt118 : (95327956748701703248483981930758302641973856522115892914622525718020700618904701501571438089456788281063719896189402627548361482418510863578015038536451917582573 : Int) * 1099511627776 ≤ (2346090153896 : Int) * 44676116441351530865032874962239747281923630256020346603266277040384206875676707086477325726384766954995419800669978638034071862178514010112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40894591975841648310141229592841079997857280687922513124591601568388081443899578240717106629928086292028004195637740334275950921651393608130383387228565879652352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) / q11EdgeS000G010082F00LogDown)) + ((q11EdgeS000G010082F00LogK : Rat) * L2.hi))) = N3.frac (2346090153896) 1099511627776 := root129_rup_cert (2346090153896 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082F00LogPositive.lo = N3.frac (1173045076947) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G010082F00LogPositive.hi = N3.frac (293261269237) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346090153894 : Int) * 549755813888 = (1173045076947 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogK : Rat) * L2.lo))) = q11EdgeS000G010082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346090153896 : Int) * 137438953472 = (293261269237 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082F00LogY * q11EdgeS000G010082F00LogP6) / ((1 : Rat) - (q11EdgeS000G010082F00LogY ^ 2))))) + ((q11EdgeS000G010082F00LogUp - q11EdgeS000G010082F00LogDown) / q11EdgeS000G010082F00LogDown)) + ((q11EdgeS000G010082F00LogK : Rat) * L2.hi))) = q11EdgeS000G010082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082F00LogValue : QI := ⟨((1173045076947 : Rat) / 549755813888), ((293261269237 : Rat) / 137438953472)⟩
theorem q11EdgeS000G010082F00LogValue_exact : logI q11EdgeS000G010082F00LogArgument = q11EdgeS000G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082F00LogArgument q11EdgeS000G010082F00LogK q11EdgeS000G010082F00LogPositive q11EdgeS000G010082F00LogValue q11EdgeS000G010082F00LogK_exact q11EdgeS000G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00LogArgument = N3.frac (211190824352173254631995895910456342764755241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (211190824352173254631995895910456342764755241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211190824352173254631995895910456342764755240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F00LogPositive.lo = N3.frac (1173045076947) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082F00LogPositive.hi = N3.frac (293261269237) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G010082F00LogValue.lo = N3.frac (1173045076947) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082F00LogValue.hi = N3.frac (293261269237) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1173045076947 : Int) * 549755813888 = (1173045076947 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082F00LogPositive.lo = q11EdgeS000G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293261269237 : Int) * 137438953472 = (293261269237 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G010082F00LogPositive.hi = q11EdgeS000G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082F00AtanMagnitude : Rat := ((14532113440206578009421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082F00AtanReduced : Rat := ((92213410850000000000 : Rat) / 14532113440206578009421)
def q11EdgeS000G010082F00AtanRatio : Rat := ((92213410850000000000 : Rat) / 14532113440206578009421)
def q11EdgeS000G010082F00AtanDown : Rat := ((3488471167 : Rat) / 549755813888)
def q11EdgeS000G010082F00AtanUp : Rat := ((6976942335 : Rat) / 1099511627776)
def q11EdgeS000G010082F00AtanIndex : Nat := 0
theorem q11EdgeS000G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082F00AtanArgument = q11EdgeS000G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082F00AtanArgument = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (14532113440206578009421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532113440206578009421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082F00AtanMagnitude = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532113440206578009421 : Int) * 92213410850000000000 = (14532113440206578009421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082F00AtanArgument = q11EdgeS000G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082F00AtanMagnitude = q11EdgeS000G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G010082F00AtanMagnitude = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (14532113440206578009421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14439900029356578009420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (14532113440206578009421 : Int) = (92213410850000000000 : Int) * 1 * (14532113440206578009421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082F00AtanMagnitude) = N3.frac (92213410850000000000) (14532113440206578009421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082F00AtanReduced = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hInt14 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 14532113440206578009421 = (92213410850000000000 : Int) * 14532113440206578009421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082F00AtanMagnitude) = q11EdgeS000G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082F00AtanIndex_exact : atIdx q11EdgeS000G010082F00AtanReduced = q11EdgeS000G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G010082F00AtanReduced = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532113440206578009421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532113440206578009420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 14532113440206578009421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13794406153406578009420 rfl
  have hBridge13 : q11EdgeS000G010082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082F00AtanIndex]
theorem q11EdgeS000G010082F00AtanRatio_exact : (q11EdgeS000G010082F00AtanReduced - (q11EdgeS000G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082F00AtanReduced * ((q11EdgeS000G010082F00AtanIndex : Rat) / 4)) = q11EdgeS000G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G010082F00AtanReduced = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 14532113440206578009421) * (14532113440206578009421 : Int) = (92213410850000000000 : Int) * 14532113440206578009421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082F00AtanReduced - ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (14532113440206578009421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532113440206578009421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082F00AtanReduced * ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082F00AtanReduced * ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (14532113440206578009421 : Int) = (92213410850000000000 : Int) * 14532113440206578009421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F00AtanReduced - ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F00AtanReduced * ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (14532113440206578009421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082F00AtanRatio = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hInt35 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532113440206578009421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 14532113440206578009421 = (92213410850000000000 : Int) * 14532113440206578009421 := rfl
  have hBridge38 : ((q11EdgeS000G010082F00AtanReduced - ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082F00AtanReduced * ((q11EdgeS000G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082F00AtanDown_exact : rdn q11EdgeS000G010082F00AtanRatio = q11EdgeS000G010082F00AtanDown := by
  have hBridge1 : q11EdgeS000G010082F00AtanRatio = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hInt2 : 0 < (14532113440206578009421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6976942334 : Int) * 14532113440206578009421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992907950397174271386 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((6976942334 : Int)+1) * 14532113440206578009421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11539205489809403738034 rfl
  have hBridge5 : (rdn q11EdgeS000G010082F00AtanRatio) = N3.frac (6976942334) 1099511627776 := root129_rdn_cert (6976942334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6976942334 : Int) * 549755813888 = (3488471167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082F00AtanRatio) = q11EdgeS000G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082F00AtanUp_exact : rup q11EdgeS000G010082F00AtanRatio = q11EdgeS000G010082F00AtanUp := by
  have hBridge1 : q11EdgeS000G010082F00AtanRatio = N3.frac (92213410850000000000) (14532113440206578009421) := rfl
  have hInt2 : 0 < (14532113440206578009421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6976942335 : Int)-1) * 14532113440206578009421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2992907950397174271385 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (6976942335 : Int) * 14532113440206578009421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11539205489809403738035 rfl
  have hBridge5 : (rup q11EdgeS000G010082F00AtanRatio) = N3.frac (6976942335) 1099511627776 := root129_rup_cert (6976942335 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082F00AtanUp = N3.frac (6976942335) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6976942335 : Int) * 1099511627776 = (6976942335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082F00AtanRatio) = q11EdgeS000G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082F00AtanH0 : Rat := ((8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G010082F00AtanH1 : Rat := ((9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G010082F00AtanH2 : Rat := ((19131090647190751053383904197515308308826592455371806539727627665377796037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G010082F00AtanH3 : Rat := ((9042758185480609867069500182294834567312715899455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G010082F00AtanH4 : Rat := ((3324436479060483317364983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082F00AtanP1 : Rat := ((12169431082990341889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G010082F00AtanP2 : Rat := ((148095052883651485456587164853108088321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G010082F00AtanP3 : Rat := ((1802232539799406851195213114930404094652960065030997978369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G010082F00AtanP4 : Rat := ((21932144688611530157980987592540307120287552713324915361687233646711136599041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G010082F00AtanP5 : Rat := ((266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G010082F00AtanP6 : Rat := ((3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G010082F00AtanH6_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 6 0 = q11EdgeS000G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082F00AtanH5_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 5 1 = q11EdgeS000G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12169431082990341889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH6)) = q11EdgeS000G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 5 0 q11EdgeS000G010082F00AtanH6 q11EdgeS000G010082F00AtanH5 q11EdgeS000G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_548eb16780157394 : q11EdgeS000G010082F00AtanH4 = N3.frac (3324436479060483317364983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanH4_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 4 2 = q11EdgeS000G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH4 = N3.frac (3324436479060483317364983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_548eb16780157394
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12169431082990341889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-12169431082990341889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH5) = N3.frac (-12169431082990341889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-12169431082990341889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324436479060483317364983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH5)) = N3.frac (3324436479060483317364983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324436479060483317364983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324436479060483317364983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH5)) = q11EdgeS000G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 4 1 q11EdgeS000G010082F00AtanH5 q11EdgeS000G010082F00AtanH4 q11EdgeS000G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3db12559fc5e3106 : q11EdgeS000G010082F00AtanH3 = N3.frac (9042758185480609867069500182294834567312715899455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanH3_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 3 3 = q11EdgeS000G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH3 = N3.frac (9042758185480609867069500182294834567312715899455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3db12559fc5e3106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH4 = N3.frac (3324436479060483317364983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_548eb16780157394
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12169431082990341889 : Int) * (3324436479060483317364983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-40456500621705616542817162452373829766672887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH4) = N3.frac (-40456500621705616542817162452373829766672887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-40456500621705616542817162452373829766672887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042758185480609867069500182294834567312715899455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH4)) = N3.frac (9042758185480609867069500182294834567312715899455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042758185480609867069500182294834567312715899455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042758185480609867069500182294834567312715899455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH4)) = q11EdgeS000G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 3 2 q11EdgeS000G010082F00AtanH4 q11EdgeS000G010082F00AtanH3 q11EdgeS000G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de36dedc23fd064e : q11EdgeS000G010082F00AtanH2 = N3.frac (19131090647190751053383904197515308308826592455371806539727627665377796037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanH2_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 2 4 = q11EdgeS000G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH2 = N3.frac (19131090647190751053383904197515308308826592455371806539727627665377796037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de36dedc23fd064e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH3 = N3.frac (9042758185480609867069500182294834567312715899455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3db12559fc5e3106
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12169431082990341889 : Int) * (9042758185480609867069500182294834567312715899455 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-110045222538353077047810543321249073576323096900998236577896598770495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH3) = N3.frac (-110045222538353077047810543321249073576323096900998236577896598770495) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-110045222538353077047810543321249073576323096900998236577896598770495 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131090647190751053383904197515308308826592455371806539727627665377796037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH3)) = N3.frac (19131090647190751053383904197515308308826592455371806539727627665377796037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131090647190751053383904197515308308826592455371806539727627665377796037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131090647190751053383904197515308308826592455371806539727627665377796037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH3)) = q11EdgeS000G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 2 3 q11EdgeS000G010082F00AtanH3 q11EdgeS000G010082F00AtanH2 q11EdgeS000G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2848c58ab25fbcfd : q11EdgeS000G010082F00AtanH1 = N3.frac (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanH1_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 1 5 = q11EdgeS000G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH1 = N3.frac (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2848c58ab25fbcfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH2 = N3.frac (19131090647190751053383904197515308308826592455371806539727627665377796037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_de36dedc23fd064e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12169431082990341889 : Int) * (19131090647190751053383904197515308308826592455371806539727627665377796037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-232814489173428942302143445961290015629409528711529083316738323011068058692943128459939293893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH2) = N3.frac (-232814489173428942302143445961290015629409528711529083316738323011068058692943128459939293893) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-232814489173428942302143445961290015629409528711529083316738323011068058692943128459939293893 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH2)) = N3.frac (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH2)) = q11EdgeS000G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 1 4 q11EdgeS000G010082F00AtanH2 q11EdgeS000G010082F00AtanH1 q11EdgeS000G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae73b85481fa753b : q11EdgeS000G010082F00AtanH0 = N3.frac (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanH0_exact : hsum (-q11EdgeS000G010082F00AtanDown ^ 2) 0 6 = q11EdgeS000G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge8 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (-12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082F00AtanH0 = N3.frac (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae73b85481fa753b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082F00AtanH1 = N3.frac (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2848c58ab25fbcfd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12169431082990341889 : Int) * (9636739945232120106863362194936197664539541384697592960326187390718644335365681413420451038876987 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-117273642628202407374383095792186250846767604374541684672092987597250487168394638527193727243707795405383381744208443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH1) = N3.frac (-117273642628202407374383095792186250846767604374541684672092987597250487168394638527193727243707795405383381744208443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-117273642628202407374383095792186250846767604374541684672092987597250487168394638527193727243707795405383381744208443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH1)) = N3.frac (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082F00AtanDown ^ 2)) * q11EdgeS000G010082F00AtanH1)) = q11EdgeS000G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082F00AtanDown ^ 2) 0 5 q11EdgeS000G010082F00AtanH1 q11EdgeS000G010082F00AtanH0 q11EdgeS000G010082F00AtanH1_exact hBridge33
theorem q11EdgeS000G010082F00AtanP0_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a1a6acfb64d5e2b : q11EdgeS000G010082F00AtanP1 = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP1_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP1 = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a1a6acfb64d5e2b
  have hBridge2 : q11EdgeS000G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP0 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12169431082990341889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (12169431082990341889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP0 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 0 q11EdgeS000G010082F00AtanP0 q11EdgeS000G010082F00AtanP1 q11EdgeS000G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_754575107d42c5e8 : q11EdgeS000G010082F00AtanP2 = N3.frac (148095052883651485456587164853108088321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP2_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP2 = N3.frac (148095052883651485456587164853108088321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_754575107d42c5e8
  have hBridge2 : q11EdgeS000G010082F00AtanP1 = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7a1a6acfb64d5e2b
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12169431082990341889 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (148095052883651485456587164853108088321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP1 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (148095052883651485456587164853108088321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148095052883651485456587164853108088321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (148095052883651485456587164853108088321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP1 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 1 q11EdgeS000G010082F00AtanP1 q11EdgeS000G010082F00AtanP2 q11EdgeS000G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4cc843e4a76f4dc3 : q11EdgeS000G010082F00AtanP3 = N3.frac (1802232539799406851195213114930404094652960065030997978369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP3_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP3 = N3.frac (1802232539799406851195213114930404094652960065030997978369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cc843e4a76f4dc3
  have hBridge2 : q11EdgeS000G010082F00AtanP2 = N3.frac (148095052883651485456587164853108088321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_754575107d42c5e8
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148095052883651485456587164853108088321 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1802232539799406851195213114930404094652960065030997978369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP2 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (1802232539799406851195213114930404094652960065030997978369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1802232539799406851195213114930404094652960065030997978369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1802232539799406851195213114930404094652960065030997978369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP2 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 2 q11EdgeS000G010082F00AtanP2 q11EdgeS000G010082F00AtanP3 q11EdgeS000G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc47e6267ea3bc1f : q11EdgeS000G010082F00AtanP4 = N3.frac (21932144688611530157980987592540307120287552713324915361687233646711136599041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP4_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP4 = N3.frac (21932144688611530157980987592540307120287552713324915361687233646711136599041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc47e6267ea3bc1f
  have hBridge2 : q11EdgeS000G010082F00AtanP3 = N3.frac (1802232539799406851195213114930404094652960065030997978369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cc843e4a76f4dc3
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1802232539799406851195213114930404094652960065030997978369 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21932144688611530157980987592540307120287552713324915361687233646711136599041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP3 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (21932144688611530157980987592540307120287552713324915361687233646711136599041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21932144688611530157980987592540307120287552713324915361687233646711136599041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21932144688611530157980987592540307120287552713324915361687233646711136599041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP3 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 3 q11EdgeS000G010082F00AtanP3 q11EdgeS000G010082F00AtanP4 q11EdgeS000G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65208de0342eaf03 : q11EdgeS000G010082F00AtanP5 = N3.frac (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP5_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP5 = N3.frac (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65208de0342eaf03
  have hBridge2 : q11EdgeS000G010082F00AtanP4 = N3.frac (21932144688611530157980987592540307120287552713324915361687233646711136599041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc47e6267ea3bc1f
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21932144688611530157980987592540307120287552713324915361687233646711136599041 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP4 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP4 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 4 q11EdgeS000G010082F00AtanP4 q11EdgeS000G010082F00AtanP5 q11EdgeS000G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01d0cf9c530b1654 : q11EdgeS000G010082F00AtanP6 = N3.frac (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanP6_exact : (q11EdgeS000G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G010082F00AtanP6 = N3.frac (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01d0cf9c530b1654
  have hBridge2 : q11EdgeS000G010082F00AtanP5 = N3.frac (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65208de0342eaf03
  have hBridge3 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3488471167 : Int) * (3488471167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (12169431082990341889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082F00AtanDown ^ 2) = (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanDown) := pow_two q11EdgeS000G010082F00AtanDown
  have hBridge10 : (q11EdgeS000G010082F00AtanDown ^ 2) = N3.frac (12169431082990341889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266901723290230688128855060337551724485935186829395385744837165252941166000785582449193299528449 : Int) * (12169431082990341889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082F00AtanP5 * (q11EdgeS000G010082F00AtanDown ^ 2)) = N3.frac (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082F00AtanP5 * (q11EdgeS000G010082F00AtanDown ^ 2)) = q11EdgeS000G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082F00AtanDown ^ 2) 5 q11EdgeS000G010082F00AtanP5 q11EdgeS000G010082F00AtanP6 q11EdgeS000G010082F00AtanP5_exact hBridge19
def q11EdgeS000G010082F00AtanSeries : QI := ⟨((119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Rat) / (45045 * 2 ^ 507)), ((119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F00AtanShifted : QI := ⟨((119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Rat) / (45045 * 2 ^ 507)), ((119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G010082F00AtanPositive : QI := ⟨((563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G010082F00AtanValue : QI := ⟨((430032994371 : Rat) / 274877906944), ((860065988743 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7f2c5fe4a08ee689 : q11EdgeS000G010082F00AtanSeries.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2114269a98f71883 : q11EdgeS000G010082F00AtanSeries.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanSeries_exact : atser q11EdgeS000G010082F00AtanRatio = q11EdgeS000G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082F00AtanRatio q11EdgeS000G010082F00AtanDown q11EdgeS000G010082F00AtanUp q11EdgeS000G010082F00AtanH0 q11EdgeS000G010082F00AtanP6 q11EdgeS000G010082F00AtanSeries
    q11EdgeS000G010082F00AtanDown_exact q11EdgeS000G010082F00AtanUp_exact q11EdgeS000G010082F00AtanH0_exact q11EdgeS000G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00AtanDown = N3.frac (3488471167) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082F00AtanUp = N3.frac (6976942335) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082F00AtanH0 = N3.frac (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae73b85481fa753b
  have hBridge7 : q11EdgeS000G010082F00AtanP6 = N3.frac (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01d0cf9c530b1654
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3488471167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3488471167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3488471167 : Int) * (8737671620469811507707625549512055611163636213014042911399541452337934009560053030548700490956035184709872439748695307717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (30481115514723104438562849995505336918444908247976558862518035973502187532698947352060111852018873006497909266311268306838947095739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) = N3.frac (30481115514723104438562849995505336918444908247976558862518035973502187532698947352060111852018873006497909266311268306838947095739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3488471167 : Int) * (3248042127511820599886139547272087563603740086901729845406792466904338327681284620617767194314342542632964991900161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) = N3.frac (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat)) = N3.frac (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((30481115514723104438562849995505336918444908247976558862518035973502187532698947352060111852018873006497909266311268306838947095739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) - ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat))) = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((30481115514723104438562849995505336918444908247976558862518035973502187532698947352060111852018873006497909266311268306838947095739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11330701311026323614379441293597110969530925906518758928124962906748586003329159364545614585284070294536566637964100191157887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (119760574558315660009787523970002640269409740110440540163453751878275376876010192303670372210629367944795046373949887140303512612921651992664554742428476663 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) + ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat))) = N3.frac (119760574558315660009787523970002640269409740110440540163453751878275376876010192303670372210629367944795046373949887140303512612921651992664554742428476663) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6976942335 : Int) * 549755813888 - (3488471167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G010082F00AtanUp - q11EdgeS000G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((119760574558315660009787523970002640269409740110440540163453751878275376876010192303670372210629367944795046373949887140303512612921651992664554742428476663 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) + ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F00AtanUp - q11EdgeS000G010082F00AtanDown)) = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082F00AtanSeries.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f2c5fe4a08ee689
  have hBridge52 : q11EdgeS000G010082F00AtanSeries.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2114269a98f71883
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) - ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat))) = q11EdgeS000G010082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanH0) + ((q11EdgeS000G010082F00AtanDown * q11EdgeS000G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G010082F00AtanUp - q11EdgeS000G010082F00AtanDown)) = q11EdgeS000G010082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aa790825c80528b7 : q11EdgeS000G010082F00AtanShifted.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77b875a1383b17c3 : q11EdgeS000G010082F00AtanShifted.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanShifted_exact : atanS q11EdgeS000G010082F00AtanReduced = q11EdgeS000G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082F00AtanReduced q11EdgeS000G010082F00AtanRatio q11EdgeS000G010082F00AtanIndex q11EdgeS000G010082F00AtanSeries q11EdgeS000G010082F00AtanShifted
    q11EdgeS000G010082F00AtanIndex_exact q11EdgeS000G010082F00AtanRatio_exact q11EdgeS000G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00AtanSeries.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f2c5fe4a08ee689
  have hBridge5 : q11EdgeS000G010082F00AtanSeries.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2114269a98f71883
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082F00AtanSeries.lo) = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082F00AtanSeries.hi) = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082F00AtanShifted.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa790825c80528b7
  have hBridge17 : q11EdgeS000G010082F00AtanShifted.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77b875a1383b17c3
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082F00AtanSeries.lo) = q11EdgeS000G010082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082F00AtanSeries.hi) = q11EdgeS000G010082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c011431c17af9136 : q11EdgeS000G010082F00AtanPositive.lo = N3.frac (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c81d9e40af975c4a : q11EdgeS000G010082F00AtanPositive.hi = N3.frac (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082F00AtanPositive_exact : atanP q11EdgeS000G010082F00AtanMagnitude = q11EdgeS000G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082F00AtanMagnitude q11EdgeS000G010082F00AtanReduced q11EdgeS000G010082F00AtanShifted q11EdgeS000G010082F00AtanPositive
    q11EdgeS000G010082F00AtanReduced_exact q11EdgeS000G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00AtanMagnitude = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (14532113440206578009421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14439900029356578009420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082F00AtanShifted.lo = N3.frac (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa790825c80528b7
  have hBridge24 : q11EdgeS000G010082F00AtanShifted.hi = N3.frac (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77b875a1383b17c3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (119760574575481085235493562796001669470585664944723450726972260849277662672680708658057132752416378249054689420934067329801042071945755272019235017284658423 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F00AtanShifted.hi) = N3.frac (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (119760574558315660009787523891480880183997317462791011998825772859426060343835192931764379266861666941723971977648778064284905471783245191573340417704319753 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F00AtanShifted.lo) = N3.frac (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082F00AtanPositive.lo = N3.frac (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c011431c17af9136
  have hBridge46 : q11EdgeS000G010082F00AtanPositive.hi = N3.frac (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c81d9e40af975c4a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082F00AtanShifted.hi) = q11EdgeS000G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082F00AtanShifted.lo) = q11EdgeS000G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082F00AtanValue_exact : atanI q11EdgeS000G010082F00AtanArgument = q11EdgeS000G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082F00AtanArgument q11EdgeS000G010082F00AtanMagnitude q11EdgeS000G010082F00AtanPositive q11EdgeS000G010082F00AtanValue
    q11EdgeS000G010082F00AtanMagnitude_exact q11EdgeS000G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00AtanArgument = N3.frac (14532113440206578009421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (14532113440206578009421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532113440206578009421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082F00AtanPositive.lo = N3.frac (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c011431c17af9136
  have hBridge10 : q11EdgeS000G010082F00AtanPositive.hi = N3.frac (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c81d9e40af975c4a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720131977484 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136092357151201987158687865246431673706074199693107897422381681225529196031985172988876631184982011414675651698189003239894532754317374071735126393580625742201263275114496 rfl
  have hInt13 : (563178955800131892874334455125269095523816839921725130908382208200295873540568111547106904607838429101064522702337606306367728304224230324727508413607453729260648675101221 : Int) * 1099511627776 < ((1720131977484 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223892701278196720201527295626613257474586544847931783833172175405062471104363863448420491151005177938014022829462225760618629650734890406016786509894574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G010082F00AtanPositive.lo) = N3.frac (1720131977484) 1099511627776 := root129_rdn_cert (1720131977484 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720131977486 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136092359130240776649141740825562221075285920408337815783473729729878920581581015384303316079215583225201697453389542290848687353343620783436589326223167210190240871350271 rfl
  have hInt17 : (563178955800459297379493336542761715687330492544211930704821753225297740997612740184780522456718163009053062098259891673020934531327256025402641490181595412634210485712347 : Int) * 1099511627776 ≤ (1720131977486 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223892699299157930711073420047482710105374824132701865472080126900712746554768021052993806256771606127487977074261686709664475051708643694315323577252032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G010082F00AtanPositive.hi) = N3.frac (1720131977486) 1099511627776 := root129_rup_cert (1720131977486 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082F00AtanValue.lo = N3.frac (430032994371) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G010082F00AtanValue.hi = N3.frac (860065988743) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720131977484 : Int) * 274877906944 = (430032994371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082F00AtanPositive.lo) = q11EdgeS000G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720131977486 : Int) * 549755813888 = (860065988743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082F00AtanPositive.hi) = q11EdgeS000G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082F00 : EV := ⟨⟨((245427213933 : Rat) / 1099511627776), ((245427213937 : Rat) / 1099511627776)⟩, ⟨((1173045076947 : Rat) / 1099511627776), ((293261269237 : Rat) / 274877906944)⟩, ⟨((430032994371 : Rat) / 274877906944), ((860065988743 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G010082F00AtU_exact : edge q11EdgeS000G010082F00U q11EdgeS000G010082Y = q11EdgeS000G010082F00 := by
  refine q11Edge082_exact q11EdgeS000G010082F00U q11EdgeS000G010082Y q11EdgeS000G010082F00LogArgument q11EdgeS000G010082F00AtanArgument q11EdgeS000G010082F00LogValue q11EdgeS000G010082F00AtanValue q11EdgeS000G010082F00
    q11EdgeS000G010082F00LogArgument_exact q11EdgeS000G010082F00AtanArgument_exact q11EdgeS000G010082F00LogValue_exact q11EdgeS000G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082F00U = N3.frac (14532113440206578009421) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (14532113440206578009421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532113440206578009421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082F00LogValue.lo = N3.frac (1173045076947) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082F00LogValue.hi = N3.frac (293261269237) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1173045076947 : Int) * (1099511627776 : Int) = (1173045076947 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) = N3.frac (1173045076947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293261269237 : Int) * (274877906944 : Int) = (293261269237 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) = N3.frac (293261269237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082F00AtanValue.lo = N3.frac (430032994371) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G010082F00AtanValue.hi = N3.frac (860065988743) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1173045076947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73533449171 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (73533449171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (422916516208473816431633367040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532113440206578009421 : Int) * (73533449171 : Int) * (422916516208473816431633367040000 : Int) = (82199725000202796291969650972307 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (82199725000202796291969650972307) (422916516208473816431633367040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (430032994371 : Int) * (2147622933871156099066888192 : Int) = (61960639357794938008359375 : Int) * 1000064860038066329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.lo) = N3.frac (61960639357794938008359375) (2147622933871156099066888192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (422916516208473816431633367040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((82199725000202796291969650972307 : Int) * 2147622933871156099066888192 + (61960639357794938008359375 : Int) * 422916516208473816431633367040000) * (5497914710710159613611233771520000 : Int) = (1227215661758591393097005462639991 : Int) * 422916516208473816431633367040000 * 2147622933871156099066888192 := rfl
  have hBridge57 : ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.lo)) = N3.frac (1227215661758591393097005462639991) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293261269237 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18383362293 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (18383362293) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532113440206578009421 : Int) * (18383362293 : Int) * (1374478677677539903402808442880000 : Int) = (267149106254292116308953010162353 : Int) * 5000324300190331645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (267149106254292116308953010162353) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (330403528287870169087213568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (860065988743 : Int) * (330403528287870169087213568 : Int) = (9532406055056458420859375 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.hi) = N3.frac (9532406055056458420859375) (330403528287870169087213568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (330403528287870169087213568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((267149106254292116308953010162353 : Int) * 330403528287870169087213568 + (9532406055056458420859375 : Int) * 1374478677677539903402808442880000) * (1374478677677539903402808442880000 : Int) = (306803915443326983339728010162353 : Int) * 1374478677677539903402808442880000 * 330403528287870169087213568 := rfl
  have hBridge77 : ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.hi)) = N3.frac (306803915443326983339728010162353) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497914710710159613611233771520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (245427213933 : Int) * 5497914710710159613611233771520000 ≤ (1227215661758591393097005462639991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539707530611076563546976095830016 rfl
  have hInt80 : (1227215661758591393097005462639991 : Int) * 1099511627776 < ((245427213933 : Int)+1) * 5497914710710159613611233771520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3958207180099083050064257675689983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.lo))) = N3.frac (245427213933) 1099511627776 := root129_rdn_cert (245427213933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374478677677539903402808442880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((245427213937 : Int)-1) * 1374478677677539903402808442880000 < (306803915443326983339728010162353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306742634270135168773421088636927 rfl
  have hInt84 : (306803915443326983339728010162353 : Int) * 1099511627776 ≤ (245427213937 : Int) * 1374478677677539903402808442880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1067736043407404734629387354243072 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.hi))) = N3.frac (245427213937) 1099511627776 := root129_rup_cert (245427213937 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082F00.g.lo = N3.frac (245427213933) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (245427213933 : Int) * 1099511627776 = (245427213933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.lo))) = q11EdgeS000G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082F00.g.hi = N3.frac (245427213937) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (245427213937 : Int) * 1099511627776 = (245427213937 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082F00AtanValue.hi))) = q11EdgeS000G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082F00.l.lo = N3.frac (1173045076947) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1173045076947 : Int) * 1099511627776 = (1173045076947 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.lo) = q11EdgeS000G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082F00.l.hi = N3.frac (293261269237) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293261269237 : Int) * 274877906944 = (293261269237 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082F00LogValue.hi) = q11EdgeS000G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082F00.a.lo = N3.frac (430032994371) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430032994371 : Int) * 274877906944 = (430032994371 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G010082F00AtanValue.lo = q11EdgeS000G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082F00.a.hi = N3.frac (860065988743) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860065988743 : Int) * 549755813888 = (860065988743 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G010082F00AtanValue.hi = q11EdgeS000G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082F00_exact : edge (q11EdgeS000G010082X + frequencyEdge 0) q11EdgeS000G010082Y = q11EdgeS000G010082F00 := by
  rw [q11EdgeS000G010082F00U_exact]
  exact q11EdgeS000G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
