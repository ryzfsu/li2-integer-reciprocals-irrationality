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
def q11EdgeS000G010082P04U : Rat := ((8281708064968663453171 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082P04LogArgument : Rat := ((68595191786507594857517523027397166109955241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082P04AtanArgument : Rat := ((8281708064968663453171 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082P04U_exact : q11EdgeS000G010082X - pinnedEdge 4 = q11EdgeS000G010082P04U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (24 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (8281708064968663453171 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 4) = N3.frac (8281708064968663453171) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P04U = N3.frac (8281708064968663453171) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281708064968663453171 : Int) * 5000324300190331645000 = (8281708064968663453171 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 4) = q11EdgeS000G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P04LogArgument_exact : q11EdgeS000G010082P04U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P04LogArgument := by
  have hBridge1 : q11EdgeS000G010082P04U = N3.frac (8281708064968663453171) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281708064968663453171 : Int) * (8281708064968663453171 : Int) * (25003243107073929899141173135088406025000000 : Int) = (68586688473367003959795023027397166109955241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082P04U * q11EdgeS000G010082P04U) = N3.frac (68586688473367003959795023027397166109955241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04U ^ 2) = (q11EdgeS000G010082P04U * q11EdgeS000G010082P04U) := pow_two q11EdgeS000G010082P04U
  have hBridge8 : (q11EdgeS000G010082P04U ^ 2) = N3.frac (68586688473367003959795023027397166109955241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68586688473367003959795023027397166109955241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P04U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P04LogArgument = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 = (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P04U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P04AtanArgument_exact : q11EdgeS000G010082P04U / q11EdgeS000G010082Y = q11EdgeS000G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P04U = N3.frac (8281708064968663453171) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281708064968663453171 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (8281708064968663453171 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P04U / q11EdgeS000G010082Y) = N3.frac (8281708064968663453171) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P04AtanArgument = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281708064968663453171 : Int) * 92213410850000000000 = (8281708064968663453171 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P04U / q11EdgeS000G010082Y) = q11EdgeS000G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P04LogK : Int := 2
def q11EdgeS000G010082P04LogDown : Rat := ((754114282853 : Rat) / 1099511627776)
def q11EdgeS000G010082P04LogUp : Rat := ((377057141427 : Rat) / 549755813888)
def q11EdgeS000G010082P04LogY : Rat := ((-345397344923 : Rat) / 1853625910629)
theorem q11EdgeS000G010082P04LogK_exact : logRed q11EdgeS000G010082P04LogArgument = q11EdgeS000G010082P04LogK := by
  have hBridge1 : q11EdgeS000G010082P04LogArgument = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7095002443943492692820737952293983872961639 : Int) * 68595191786507594857517523027397166109955241 + (19464797077877924249571916282367385009834736 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P04LogArgument.num = (68595191786507594857517523027397166109955241 : Int) ∧ q11EdgeS000G010082P04LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-7095002443943492692820737952293983872961639) (19464797077877924249571916282367385009834736) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68595191786507594857517523027397166109955241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68595191786507594857517523027397166109955241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68595191786507594857517523027397166109955241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50006486214147859798282346270176812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68595191786507594857517523027397166109955241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P04LogArgument / pow2z (1 : Int)) = N3.frac (68595191786507594857517523027397166109955241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50006486214147859798282346270176812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50006486214147859798282346270176812049999999 rfl
  have hInt41 : (4 : Int) * 50006486214147859798282346270176812050000000 < (68595191786507594857517523027397166109955241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5759630502931345379423184001484250129865722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68595191786507594857517523027397166109955241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G010082P04LogDown_exact : rdn (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK) = q11EdgeS000G010082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogArgument = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68595191786507594857517523027397166109955241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK) = N3.frac (68595191786507594857517523027397166109955241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754114282853 : Int) * 100012972428295719596564692540353624100000000 ≤ (68595191786507594857517523027397166109955241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28782547402856936807809552815311273112374016 rfl
  have hInt18 : (68595191786507594857517523027397166109955241 : Int) * 1099511627776 < ((754114282853 : Int)+1) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71230425025438782788755139725042350987625983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK)) = N3.frac (754114282853) 1099511627776 := root129_rdn_cert (754114282853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P04LogDown = N3.frac (754114282853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754114282853 : Int) * 1099511627776 = (754114282853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK)) = q11EdgeS000G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P04LogUp_exact : rup (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK) = q11EdgeS000G010082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogArgument = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68595191786507594857517523027397166109955241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (68595191786507594857517523027397166109955241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK) = N3.frac (68595191786507594857517523027397166109955241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754114282854 : Int)-1) * 100012972428295719596564692540353624100000000 < (68595191786507594857517523027397166109955241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28782547402856936807809552815311273112374015 rfl
  have hInt18 : (68595191786507594857517523027397166109955241 : Int) * 1099511627776 ≤ (754114282854 : Int) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71230425025438782788755139725042350987625984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK)) = N3.frac (754114282854) 1099511627776 := root129_rup_cert (754114282854 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P04LogUp = N3.frac (377057141427) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754114282854 : Int) * 549755813888 = (377057141427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P04LogArgument / pow2z q11EdgeS000G010082P04LogK)) = q11EdgeS000G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P04LogY_exact : logCoordinate q11EdgeS000G010082P04LogDown = q11EdgeS000G010082P04LogY := by
  have hBridge1 : q11EdgeS000G010082P04LogDown = N3.frac (754114282853) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754114282853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345397344923 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P04LogDown - (1 : Rat)) = N3.frac (-345397344923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754114282853 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853625910629 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P04LogDown + (1 : Rat)) = N3.frac (1853625910629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345397344923 : Int) * 1099511627776 * (1853625910629 : Int) = (-345397344923 : Int) * 1099511627776 * (1853625910629 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P04LogDown - (1 : Rat)) / (q11EdgeS000G010082P04LogDown + (1 : Rat))) = N3.frac (-345397344923) (1853625910629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P04LogDown = ((q11EdgeS000G010082P04LogDown - (1 : Rat)) / (q11EdgeS000G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P04LogDown = N3.frac (-345397344923) (1853625910629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt23 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345397344923 : Int) * 1853625910629 = (-345397344923 : Int) * 1853625910629 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P04LogDown = q11EdgeS000G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P04LogH0 : Rat := ((62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404 : Rat) / 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795)
def q11EdgeS000G010082P04LogH1 : Rat := ((6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921 : Rat) / 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995)
def q11EdgeS000G010082P04LogH2 : Rat := ((1067660741116402891565603626048283425739556379143777622892358683650702079264 : Rat) / 5205614747133635472114167322628509701734059915662695297790166357827440464195)
def q11EdgeS000G010082P04LogH3 : Rat := ((44489424385182320676337282813919660292142850461165 : Rat) / 303010610641351732299000056958565307597811620529279)
def q11EdgeS000G010082P04LogH4 : Rat := ((1439589374630585368585756 : Rat) / 12598406394035694815644017)
def q11EdgeS000G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P04LogP1 : Rat := ((119299325879857833875929 : Rat) / 3435929016555189495175641)
def q11EdgeS000G010082P04LogP2 : Rat := ((14232329155388517128870734728691873370965613041 : Rat) / 11805608206805911648012989232151895101213439760881)
def q11EdgeS000G010082P04LogP3 : Rat := ((1697907273938096507894587464228893441820960663059050682727338618390089 : Rat) / 40563231795846510172318186929572802870655012329839184138624672918135899721)
def q11EdgeS000G010082P04LogP4 : Rat := ((202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681 : Rat) / 139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161)
def q11EdgeS000G010082P04LogP5 : Rat := ((24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649 : Rat) / 478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201)
def q11EdgeS000G010082P04LogP6 : Rat := ((2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921 : Rat) / 1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841)
theorem q11EdgeS000G010082P04LogH6_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 6 0 = q11EdgeS000G010082P04LogH6 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P04LogH5_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 5 1 = q11EdgeS000G010082P04LogH5 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435929016555189495175641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH6)) = q11EdgeS000G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 5 0 q11EdgeS000G010082P04LogH6 q11EdgeS000G010082P04LogH5 q11EdgeS000G010082P04LogH6_exact hBridge32
theorem q11EdgeS000G010082P04LogH4_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 4 2 = q11EdgeS000G010082P04LogH4 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH4 = N3.frac (1439589374630585368585756) (12598406394035694815644017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37795219182107084446932051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (1 : Int) * (37795219182107084446932051 : Int) = (119299325879857833875929 : Int) * 3435929016555189495175641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH5) = N3.frac (119299325879857833875929) (37795219182107084446932051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37795219182107084446932051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12598406394035694815644017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37795219182107084446932051 + (119299325879857833875929 : Int) * 9) * (12598406394035694815644017 : Int) = (1439589374630585368585756 : Int) * 9 * 37795219182107084446932051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH5)) = N3.frac (1439589374630585368585756) (12598406394035694815644017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12598406394035694815644017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12598406394035694815644017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1439589374630585368585756 : Int) * 12598406394035694815644017 = (1439589374630585368585756 : Int) * 12598406394035694815644017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH5)) = q11EdgeS000G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 4 1 q11EdgeS000G010082P04LogH5 q11EdgeS000G010082P04LogH4 q11EdgeS000G010082P04LogH5_exact hBridge32
theorem q11EdgeS000G010082P04LogH3_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 3 3 = q11EdgeS000G010082P04LogH3 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH3 = N3.frac (44489424385182320676337282813919660292142850461165) (303010610641351732299000056958565307597811620529279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH4 = N3.frac (1439589374630585368585756) (12598406394035694815644017) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12598406394035694815644017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43287230091621676042714293851223615371115945789897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (1439589374630585368585756 : Int) * (43287230091621676042714293851223615371115945789897 : Int) = (171742041937234947660426994670863560146700667324 : Int) * 3435929016555189495175641 * 12598406394035694815644017 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH4) = N3.frac (171742041937234947660426994670863560146700667324) (43287230091621676042714293851223615371115945789897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43287230091621676042714293851223615371115945789897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303010610641351732299000056958565307597811620529279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43287230091621676042714293851223615371115945789897 + (171742041937234947660426994670863560146700667324 : Int) * 7) * (303010610641351732299000056958565307597811620529279 : Int) = (44489424385182320676337282813919660292142850461165 : Int) * 7 * 43287230091621676042714293851223615371115945789897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH4)) = N3.frac (44489424385182320676337282813919660292142850461165) (303010610641351732299000056958565307597811620529279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303010610641351732299000056958565307597811620529279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303010610641351732299000056958565307597811620529279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44489424385182320676337282813919660292142850461165 : Int) * 303010610641351732299000056958565307597811620529279 = (44489424385182320676337282813919660292142850461165 : Int) * 303010610641351732299000056958565307597811620529279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH4)) = q11EdgeS000G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 3 2 q11EdgeS000G010082P04LogH4 q11EdgeS000G010082P04LogH3 q11EdgeS000G010082P04LogH4_exact hBridge32
theorem q11EdgeS000G010082P04LogH2_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 2 4 = q11EdgeS000G010082P04LogH2 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH2 = N3.frac (1067660741116402891565603626048283425739556379143777622892358683650702079264) (5205614747133635472114167322628509701734059915662695297790166357827440464195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH3 = N3.frac (44489424385182320676337282813919660292142850461165) (303010610641351732299000056958565307597811620529279) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303010610641351732299000056958565307597811620529279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1041122949426727094422833464525701940346811983132539059558033271565488092839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (44489424385182320676337282813919660292142850461165 : Int) * (1041122949426727094422833464525701940346811983132539059558033271565488092839 : Int) = (5307558337935159428554032304516297078548879202247712666865082417042797285 : Int) * 3435929016555189495175641 * 303010610641351732299000056958565307597811620529279 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH3) = N3.frac (5307558337935159428554032304516297078548879202247712666865082417042797285) (1041122949426727094422833464525701940346811983132539059558033271565488092839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1041122949426727094422833464525701940346811983132539059558033271565488092839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5205614747133635472114167322628509701734059915662695297790166357827440464195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1041122949426727094422833464525701940346811983132539059558033271565488092839 + (5307558337935159428554032304516297078548879202247712666865082417042797285 : Int) * 5) * (5205614747133635472114167322628509701734059915662695297790166357827440464195 : Int) = (1067660741116402891565603626048283425739556379143777622892358683650702079264 : Int) * 5 * 1041122949426727094422833464525701940346811983132539059558033271565488092839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH3)) = N3.frac (1067660741116402891565603626048283425739556379143777622892358683650702079264) (5205614747133635472114167322628509701734059915662695297790166357827440464195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5205614747133635472114167322628509701734059915662695297790166357827440464195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5205614747133635472114167322628509701734059915662695297790166357827440464195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1067660741116402891565603626048283425739556379143777622892358683650702079264 : Int) * 5205614747133635472114167322628509701734059915662695297790166357827440464195 = (1067660741116402891565603626048283425739556379143777622892358683650702079264 : Int) * 5205614747133635472114167322628509701734059915662695297790166357827440464195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH3)) = q11EdgeS000G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 2 3 q11EdgeS000G010082P04LogH3 q11EdgeS000G010082P04LogH2 q11EdgeS000G010082P04LogH3_exact hBridge32
theorem q11EdgeS000G010082P04LogH1_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 1 5 = q11EdgeS000G010082P04LogH1 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH1 = N3.frac (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921) (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH2 = N3.frac (1067660741116402891565603626048283425739556379143777622892358683650702079264) (5205614747133635472114167322628509701734059915662695297790166357827440464195) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5205614747133635472114167322628509701734059915662695297790166357827440464195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (1067660741116402891565603626048283425739556379143777622892358683650702079264 : Int) * (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) = (127371206683576278384871960038308282257369328733166099320557392956409186930411806601293096499636256 : Int) * 3435929016555189495175641 * 5205614747133635472114167322628509701734059915662695297790166357827440464195 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH2) = N3.frac (127371206683576278384871960038308282257369328733166099320557392956409186930411806601293096499636256) (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 + (127371206683576278384871960038308282257369328733166099320557392956409186930411806601293096499636256 : Int) * 3) * (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) = (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921 : Int) * 3 * 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH2)) = N3.frac (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921) (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921 : Int) * 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 = (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921 : Int) * 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH2)) = q11EdgeS000G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 1 4 q11EdgeS000G010082P04LogH2 q11EdgeS000G010082P04LogH1 q11EdgeS000G010082P04LogH2_exact hBridge32
theorem q11EdgeS000G010082P04LogH0_exact : hsum (q11EdgeS000G010082P04LogY ^ 2) 0 6 = q11EdgeS000G010082P04LogH0 := by
  have hBridge1 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt2 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge6 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge8 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P04LogH0 = N3.frac (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404) (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P04LogH1 = N3.frac (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921) (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995) := rfl
  have hInt19 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119299325879857833875929 : Int) * (6089412126244930802299512467897234908650299600843197787268150619187159171232904526546012130531860921 : Int) * (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) = (726462761665651992361720202525020743656370233338125564760393219830491526115270921347432289335794935863576471893086597670609 : Int) * 3435929016555189495175641 * 17886122758684063571743921523576779879178790816330095063842779678692249952907478159834157102096673995 := rfl
  have hBridge23 : ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH1) = N3.frac (726462761665651992361720202525020743656370233338125564760393219830491526115270921347432289335794935863576471893086597670609) (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 + (726462761665651992361720202525020743656370233338125564760393219830491526115270921347432289335794935863576471893086597670609 : Int) * 1) * (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) = (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404 : Int) * 1 * 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH1)) = N3.frac (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404) (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404 : Int) * 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 = (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404 : Int) * 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P04LogY ^ 2) * q11EdgeS000G010082P04LogH1)) = q11EdgeS000G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 0 5 q11EdgeS000G010082P04LogH1 q11EdgeS000G010082P04LogH0 q11EdgeS000G010082P04LogH1_exact hBridge32
theorem q11EdgeS000G010082P04LogP0_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P04LogP0 := by
  have hBridge1 : q11EdgeS000G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P04LogP1_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P04LogP1 := by
  have hBridge1 : q11EdgeS000G010082P04LogP1 = N3.frac (119299325879857833875929) (3435929016555189495175641) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119299325879857833875929 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP0 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119299325879857833875929 : Int) * 3435929016555189495175641 = (119299325879857833875929 : Int) * 3435929016555189495175641 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP0 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 0 q11EdgeS000G010082P04LogP0 q11EdgeS000G010082P04LogP1 q11EdgeS000G010082P04LogP0_exact hBridge19
theorem q11EdgeS000G010082P04LogP2_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P04LogP2 := by
  have hBridge1 : q11EdgeS000G010082P04LogP2 = N3.frac (14232329155388517128870734728691873370965613041) (11805608206805911648012989232151895101213439760881) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP1 = N3.frac (119299325879857833875929) (3435929016555189495175641) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11805608206805911648012989232151895101213439760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119299325879857833875929 : Int) * (119299325879857833875929 : Int) * (11805608206805911648012989232151895101213439760881 : Int) = (14232329155388517128870734728691873370965613041 : Int) * 3435929016555189495175641 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP1 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (14232329155388517128870734728691873370965613041) (11805608206805911648012989232151895101213439760881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11805608206805911648012989232151895101213439760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11805608206805911648012989232151895101213439760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14232329155388517128870734728691873370965613041 : Int) * 11805608206805911648012989232151895101213439760881 = (14232329155388517128870734728691873370965613041 : Int) * 11805608206805911648012989232151895101213439760881 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP1 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 1 q11EdgeS000G010082P04LogP1 q11EdgeS000G010082P04LogP2 q11EdgeS000G010082P04LogP1_exact hBridge19
theorem q11EdgeS000G010082P04LogP3_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P04LogP3 := by
  have hBridge1 : q11EdgeS000G010082P04LogP3 = N3.frac (1697907273938096507894587464228893441820960663059050682727338618390089) (40563231795846510172318186929572802870655012329839184138624672918135899721) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP2 = N3.frac (14232329155388517128870734728691873370965613041) (11805608206805911648012989232151895101213439760881) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (11805608206805911648012989232151895101213439760881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40563231795846510172318186929572802870655012329839184138624672918135899721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14232329155388517128870734728691873370965613041 : Int) * (119299325879857833875929 : Int) * (40563231795846510172318186929572802870655012329839184138624672918135899721 : Int) = (1697907273938096507894587464228893441820960663059050682727338618390089 : Int) * 11805608206805911648012989232151895101213439760881 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP2 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (1697907273938096507894587464228893441820960663059050682727338618390089) (40563231795846510172318186929572802870655012329839184138624672918135899721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40563231795846510172318186929572802870655012329839184138624672918135899721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40563231795846510172318186929572802870655012329839184138624672918135899721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1697907273938096507894587464228893441820960663059050682727338618390089 : Int) * 40563231795846510172318186929572802870655012329839184138624672918135899721 = (1697907273938096507894587464228893441820960663059050682727338618390089 : Int) * 40563231795846510172318186929572802870655012329839184138624672918135899721 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP2 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 2 q11EdgeS000G010082P04LogP2 q11EdgeS000G010082P04LogP3 q11EdgeS000G010082P04LogP2_exact hBridge19
theorem q11EdgeS000G010082P04LogP4_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P04LogP4 := by
  have hBridge1 : q11EdgeS000G010082P04LogP4 = N3.frac (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681) (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP3 = N3.frac (1697907273938096507894587464228893441820960663059050682727338618390089) (40563231795846510172318186929572802870655012329839184138624672918135899721) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (40563231795846510172318186929572802870655012329839184138624672918135899721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1697907273938096507894587464228893441820960663059050682727338618390089 : Int) * (119299325879857833875929 : Int) * (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 : Int) = (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681 : Int) * 40563231795846510172318186929572802870655012329839184138624672918135899721 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP3 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681) (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681 : Int) * 139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 = (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681 : Int) * 139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP3 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 3 q11EdgeS000G010082P04LogP3 q11EdgeS000G010082P04LogP4 q11EdgeS000G010082P04LogP3_exact hBridge19
theorem q11EdgeS000G010082P04LogP5_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P04LogP5 := by
  have hBridge1 : q11EdgeS000G010082P04LogP5 = N3.frac (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649) (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP4 = N3.frac (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681) (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202559193187322021346038645770290687875164680617549608168332393594668096494517644884949267681 : Int) * (119299325879857833875929 : Int) * (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 : Int) = (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649 : Int) * 139372385132603092766835752131767115941652915451922818679294387106692856775902427219486938457896161 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP4 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649) (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649 : Int) * 478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 = (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649 : Int) * 478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP4 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 4 q11EdgeS000G010082P04LogP4 q11EdgeS000G010082P04LogP5 q11EdgeS000G010082P04LogP4_exact hBridge19
theorem q11EdgeS000G010082P04LogP6_exact : (q11EdgeS000G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P04LogP6 := by
  have hBridge1 : q11EdgeS000G010082P04LogP6 = N3.frac (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921) (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841) := rfl
  have hBridge2 : q11EdgeS000G010082P04LogP5 = N3.frac (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649) (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201) := rfl
  have hBridge3 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hInt4 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge8 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge10 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge9.trans hBridge8
  have hInt11 : (478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24165175198015408653670990168392880954609696026360973754595964473115877296017798160249372796668958468170322363550649 : Int) * (119299325879857833875929 : Int) * (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 : Int) = (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921 : Int) * 478873622183616058192105607461455722809202172099684805298832969270247467926004622987590609274729199635700929745712034614201 * 3435929016555189495175641 := rfl
  have hBridge15 : (q11EdgeS000G010082P04LogP5 * (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921) (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921 : Int) * 1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 = (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921 : Int) * 1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 := rfl
  have hBridge19 : (q11EdgeS000G010082P04LogP5 * (q11EdgeS000G010082P04LogY ^ 2)) = q11EdgeS000G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04LogY ^ 2) 5 q11EdgeS000G010082P04LogP5 q11EdgeS000G010082P04LogP6 q11EdgeS000G010082P04LogP5_exact hBridge19
def q11EdgeS000G010082P04LogPositive : QI := ⟨((277411429217 : Rat) / 274877906944), ((554822859179 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082P04LogPositive_exact : logPos q11EdgeS000G010082P04LogArgument q11EdgeS000G010082P04LogK = q11EdgeS000G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P04LogArgument q11EdgeS000G010082P04LogK q11EdgeS000G010082P04LogDown q11EdgeS000G010082P04LogUp q11EdgeS000G010082P04LogY q11EdgeS000G010082P04LogH0 q11EdgeS000G010082P04LogP6 q11EdgeS000G010082P04LogPositive
    q11EdgeS000G010082P04LogDown_exact q11EdgeS000G010082P04LogUp_exact q11EdgeS000G010082P04LogY_exact q11EdgeS000G010082P04LogH0_exact q11EdgeS000G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04LogDown = N3.frac (754114282853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P04LogUp = N3.frac (377057141427) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P04LogY = N3.frac (-345397344923) (1853625910629) := rfl
  have hBridge7 : q11EdgeS000G010082P04LogH0 = N3.frac (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404) (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795) := rfl
  have hBridge8 : q11EdgeS000G010082P04LogP6 = N3.frac (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921) (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754114282853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754114282852 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853625910629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853625910628 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345397344923 : Int) * 1 < (0 : Int) * 1853625910629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345397344922 rfl
  have hBridge16 : q11EdgeS000G010082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P04LogY) = N3.frac (345397344923) (1853625910629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345397344923) (1853625910629))
  have hInt18 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345397344923 : Int) * (62181910941896379460348606493411838504170648986131008911443957609512249909952530871421560479592708889111862455926131039826404 : Int) * (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) = (-21477466941569451588190920238827366310916602021915452328251995388436893127941649995953198488308788174728498115820451768171817112430746892 : Int) * 1853625910629 * 61455448180230727467986886290886817760514278752792883346683564389681758383837259950074128190256913953248285984033044442155795 := rfl
  have hBridge22 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0) = N3.frac (-21477466941569451588190920238827366310916602021915452328251995388436893127941649995953198488308788174728498115820451768171817112430746892) (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21477466941569451588190920238827366310916602021915452328251995388436893127941649995953198488308788174728498115820451768171817112430746892 : Int) * (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) = (-42954933883138903176381840477654732621833204043830904656503990776873786255883299991906396976617576349456996231640903536343634224861493784 : Int) * 1 * 113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) = N3.frac (-42954933883138903176381840477654732621833204043830904656503990776873786255883299991906396976617576349456996231640903536343634224861493784) (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3049911166895254005924490066523669752569817484021930934655208946367665621429507479120543516285439830952458183988548141160759052268517513328748044944108055471989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345397344923 : Int) * (2882889110891898296940269003821750823818134450960112703499007883529725279947959629044028709047942806901125723588780460782999512466173427921 : Int) * (3049911166895254005924490066523669752569817484021930934655208946367665621429507479120543516285439830952458183988548141160759052268517513328748044944108055471989 : Int) = (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 1853625910629 * 1645375773723573298698852597308640052869504230638971146871428925475872759733480156871665921854297972186904076822591175821096071470563380490167877841 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) = N3.frac (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083) (3049911166895254005924490066523669752569817484021930934655208946367665621429507479120543516285439830952458183988548141160759052268517513328748044944108055471989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853625910629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345397344923 : Int) * (-345397344923 : Int) * (3435929016555189495175641 : Int) = (119299325879857833875929 : Int) * 1853625910629 * 1853625910629 := rfl
  have hBridge37 : (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) = N3.frac (119299325879857833875929) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P04LogY ^ 2) = (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogY) := pow_two q11EdgeS000G010082P04LogY
  have hBridge39 : (q11EdgeS000G010082P04LogY ^ 2) = N3.frac (119299325879857833875929) (3435929016555189495175641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435929016555189495175641 - (119299325879857833875929 : Int) * 1) * (3435929016555189495175641 : Int) = (3316629690675331661299712 : Int) * 1 * 3435929016555189495175641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2)) = N3.frac (3316629690675331661299712) (3435929016555189495175641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3049911166895254005924490066523669752569817484021930934655208946367665621429507479120543516285439830952458183988548141160759052268517513328748044944108055471989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435929016555189495175641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2944014815587959757792804039988608497359411213818653926306396307997430865605514131601799942266439219440760842440056997829629497955524267472564298918489067880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316629690675331661299712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 3435929016555189495175641 * (2944014815587959757792804039988608497359411213818653926306396307997430865605514131601799942266439219440760842440056997829629497955524267472564298918489067880448 : Int) = (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 3049911166895254005924490066523669752569817484021930934655208946367665621429507479120543516285439830952458183988548141160759052268517513328748044944108055471989 * (3316629690675331661299712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))) = N3.frac (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083) (2944014815587959757792804039988608497359411213818653926306396307997430865605514131601799942266439219440760842440056997829629497955524267472564298918489067880448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2944014815587959757792804039988608497359411213818653926306396307997430865605514131601799942266439219440760842440056997829629497955524267472564298918489067880448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * (1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 : Int) = (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 1 * 2944014815587959757792804039988608497359411213818653926306396307997430865605514131601799942266439219440760842440056997829629497955524267472564298918489067880448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2)))) = N3.frac (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083) (1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G010082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G010082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377057141427 : Int) * 1099511627776 - (754114282853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754114282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754114282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754114282853 : Int) = (1 : Int) * 1099511627776 * (754114282853 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) / q11EdgeS000G010082P04LogDown) = N3.frac (1) (754114282853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42954933883138903176381840477654732621833204043830904656503990776873786255883299991906396976617576349456996231640903536343634224861493784 : Int) * 1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 - (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055) * (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) = (-213698414000082219468367775147549410474041704032342557928675074710569160430080105005417814999347040512984982051151071192986863518995162451253046142960637454592267 : Int) * 113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 * 1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) = N3.frac (-213698414000082219468367775147549410474041704032342557928675074710569160430080105005417814999347040512984982051151071192986863518995162451253046142960637454592267) (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-213698414000082219468367775147549410474041704032342557928675074710569160430080105005417814999347040512984982051151071192986863518995162451253046142960637454592267 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) * (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Int) = (54545047764420119282918763089183166475695467266647825142760305171055820864803166257742677455878846676519134420369741154590391446480585653165505707180528634465318674711170970341 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogK : Rat) * L2.lo)) = N3.frac (54545047764420119282918763089183166475695467266647825142760305171055820864803166257742677455878846676519134420369741154590391446480585653165505707180528634465318674711170970341) (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42954933883138903176381840477654732621833204043830904656503990776873786255883299991906396976617576349456996231640903536343634224861493784 : Int) * 1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 + (995742244609489792234514368641426874504071588780659275965400854935812733241618147482999512772546712618804906307381962225988557261819741853566915795083 : Int) * 113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055) * (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) = (-213698413233360691119060635126973346620143010664207434567567432217210502129504300409371841437437415678124013334671293336302752604983973359651844915714112292378357 : Int) * 113915411096193503118174315546375353755305250392502854770526891148931405995750296290296346942718251892053150439686669358118262822764445055 * 1472007407793979878896402019994304248679705606909326963153198153998715432802757065800899971133219609720380421220028498914814748977762133736282149459244533940224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) = N3.frac (-213698413233360691119060635126973346620143010664207434567567432217210502129504300409371841437437415678124013334671293336302752604983973359651844915714112292378357) (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754114282853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-213698413233360691119060635126973346620143010664207434567567432217210502129504300409371841437437415678124013334671293336302752604983973359651844915714112292378357 : Int) * 754114282853 + (1 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) * (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) = (-213698413232609183204561747540187709179888751696062333506038511756677688435286246387075707030961947494161525817663434028630859205359858286232418198290270109292277 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 * 754114282853 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) / q11EdgeS000G010082P04LogDown)) = N3.frac (-213698413232609183204561747540187709179888751696062333506038511756677688435286246387075707030961947494161525817663434028630859205359858286232418198290270109292277) (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-213698413232609183204561747540187709179888751696062333506038511756677688435286246387075707030961947494161525817663434028630859205359858286232418198290270109292277 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240) * (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Int) = (54545047837612051604938289886607775259503525232086271063143752462545579714559580785342118874683322075487845244502681090640872979337977593204666941214422619095610351717283859739 : Int) * 566722852000682253375114777697807135741686658660090880813981289289505441629061470333346488886289549742346462169710972082203678356438421488468627541809145566986240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) / q11EdgeS000G010082P04LogDown)) + ((q11EdgeS000G010082P04LogK : Rat) * L2.hi)) = N3.frac (54545047837612051604938289886607775259503525232086271063143752462545579714559580785342118874683322075487845244502681090640872979337977593204666941214422619095610351717283859739) (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109645716868 : Int) * 54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 ≤ (54545047764420119282918763089183166475695467266647825142760305171055820864803166257742677455878846676519134420369741154590391446480585653165505707180528634465318674711170970341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28730579361464147541920163920834284683165389353239615530298355797910905679519326772077289843554494524841030051934530724906027235408655891171303982129736218250640250670327791616 rfl
  have hInt115 : (54545047764420119282918763089183166475695467266647825142760305171055820864803166257742677455878846676519134420369741154590391446480585653165505707180528634465318674711170970341 : Int) * 1099511627776 < ((1109645716868 : Int)+1) * 54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25316323485890956272692680326774580648645243224665169703578949165153807000254144138314182866701085399012506760820193022557549878356910122972508916678661605749359749329672208383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogK : Rat) * L2.lo))) = N3.frac (1109645716868) 1099511627776 := root129_rdn_cert (1109645716868 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109645718358 : Int)-1) * 54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 < (54545047837612051604938289886607775259503525232086271063143752462545579714559580785342118874683322075487845244502681090640872979337977593204666941214422619095610351717283859739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28272887104231884276978887756019291141721904305565031839194370723930483835097053297238106066830257841563968767453165452298345304961618449357563453092103624906653575079960510463 rfl
  have hInt119 : (54545047837612051604938289886607775259503525232086271063143752462545579714559580785342118874683322075487845244502681090640872979337977593204666941214422619095610351717283859739 : Int) * 1099511627776 ≤ (1109645718358 : Int) * 54046902847355103814612844247608865331810632577904785233877304963064712679773470910391472710255579923853536812754723747463577113765566014143812898808397824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25774015743123219537633956491589574190088728272339753394682934239134228844676417613153366643425322082289568045301558295165231808803947564786249445716294199093346424920039489536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) / q11EdgeS000G010082P04LogDown)) + ((q11EdgeS000G010082P04LogK : Rat) * L2.hi))) = N3.frac (1109645718358) 1099511627776 := root129_rup_cert (1109645718358 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P04LogPositive.lo = N3.frac (277411429217) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G010082P04LogPositive.hi = N3.frac (554822859179) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109645716868 : Int) * 274877906944 = (277411429217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogK : Rat) * L2.lo))) = q11EdgeS000G010082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109645718358 : Int) * 549755813888 = (554822859179 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P04LogY * q11EdgeS000G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P04LogY) * q11EdgeS000G010082P04LogP6) / ((1 : Rat) - (q11EdgeS000G010082P04LogY ^ 2))))) + ((q11EdgeS000G010082P04LogUp - q11EdgeS000G010082P04LogDown) / q11EdgeS000G010082P04LogDown)) + ((q11EdgeS000G010082P04LogK : Rat) * L2.hi))) = q11EdgeS000G010082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P04LogValue : QI := ⟨((277411429217 : Rat) / 274877906944), ((554822859179 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082P04LogValue_exact : logI q11EdgeS000G010082P04LogArgument = q11EdgeS000G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P04LogArgument q11EdgeS000G010082P04LogK q11EdgeS000G010082P04LogPositive q11EdgeS000G010082P04LogValue q11EdgeS000G010082P04LogK_exact q11EdgeS000G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04LogArgument = N3.frac (68595191786507594857517523027397166109955241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (68595191786507594857517523027397166109955241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68595191786507594857517523027397166109955240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P04LogPositive.lo = N3.frac (277411429217) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G010082P04LogPositive.hi = N3.frac (554822859179) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G010082P04LogValue.lo = N3.frac (277411429217) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G010082P04LogValue.hi = N3.frac (554822859179) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (277411429217 : Int) * 274877906944 = (277411429217 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G010082P04LogPositive.lo = q11EdgeS000G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554822859179 : Int) * 549755813888 = (554822859179 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G010082P04LogPositive.hi = q11EdgeS000G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P04AtanMagnitude : Rat := ((8281708064968663453171 : Rat) / 92213410850000000000)
def q11EdgeS000G010082P04AtanReduced : Rat := ((92213410850000000000 : Rat) / 8281708064968663453171)
def q11EdgeS000G010082P04AtanRatio : Rat := ((92213410850000000000 : Rat) / 8281708064968663453171)
def q11EdgeS000G010082P04AtanDown : Rat := ((12242609455 : Rat) / 1099511627776)
def q11EdgeS000G010082P04AtanUp : Rat := ((765163091 : Rat) / 68719476736)
def q11EdgeS000G010082P04AtanIndex : Nat := 0
theorem q11EdgeS000G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P04AtanArgument = q11EdgeS000G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P04AtanArgument = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (8281708064968663453171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281708064968663453171 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P04AtanMagnitude = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281708064968663453171 : Int) * 92213410850000000000 = (8281708064968663453171 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P04AtanArgument = q11EdgeS000G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P04AtanMagnitude = q11EdgeS000G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P04AtanMagnitude = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (8281708064968663453171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8189494654118663453170 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (8281708064968663453171 : Int) = (92213410850000000000 : Int) * 1 * (8281708064968663453171 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P04AtanMagnitude) = N3.frac (92213410850000000000) (8281708064968663453171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P04AtanReduced = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hInt14 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 8281708064968663453171 = (92213410850000000000 : Int) * 8281708064968663453171 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P04AtanMagnitude) = q11EdgeS000G010082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P04AtanIndex_exact : atIdx q11EdgeS000G010082P04AtanReduced = q11EdgeS000G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P04AtanReduced = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281708064968663453171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281708064968663453170 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 8281708064968663453171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7544000778168663453170 rfl
  have hBridge13 : q11EdgeS000G010082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P04AtanIndex]
theorem q11EdgeS000G010082P04AtanRatio_exact : (q11EdgeS000G010082P04AtanReduced - (q11EdgeS000G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P04AtanReduced * ((q11EdgeS000G010082P04AtanIndex : Rat) / 4)) = q11EdgeS000G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P04AtanReduced = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 8281708064968663453171) * (8281708064968663453171 : Int) = (92213410850000000000 : Int) * 8281708064968663453171 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P04AtanReduced - ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (8281708064968663453171) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281708064968663453171 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P04AtanReduced * ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P04AtanReduced * ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (8281708064968663453171 : Int) = (92213410850000000000 : Int) * 8281708064968663453171 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P04AtanReduced - ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P04AtanReduced * ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (8281708064968663453171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P04AtanRatio = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hInt35 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281708064968663453171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 8281708064968663453171 = (92213410850000000000 : Int) * 8281708064968663453171 := rfl
  have hBridge38 : ((q11EdgeS000G010082P04AtanReduced - ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P04AtanReduced * ((q11EdgeS000G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P04AtanDown_exact : rdn q11EdgeS000G010082P04AtanRatio = q11EdgeS000G010082P04AtanDown := by
  have hBridge1 : q11EdgeS000G010082P04AtanRatio = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hInt2 : 0 < (8281708064968663453171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12242609455 : Int) * 8281708064968663453171 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6725446299095765668195 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((12242609455 : Int)+1) * 8281708064968663453171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1556261765872897784975 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P04AtanRatio) = N3.frac (12242609455) 1099511627776 := root129_rdn_cert (12242609455 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12242609455 : Int) * 1099511627776 = (12242609455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P04AtanRatio) = q11EdgeS000G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P04AtanUp_exact : rup q11EdgeS000G010082P04AtanRatio = q11EdgeS000G010082P04AtanUp := by
  have hBridge1 : q11EdgeS000G010082P04AtanRatio = N3.frac (92213410850000000000) (8281708064968663453171) := rfl
  have hInt2 : 0 < (8281708064968663453171 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12242609456 : Int)-1) * 8281708064968663453171 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6725446299095765668194 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (12242609456 : Int) * 8281708064968663453171 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556261765872897784976 rfl
  have hBridge5 : (rup q11EdgeS000G010082P04AtanRatio) = N3.frac (12242609456) 1099511627776 := root129_rup_cert (12242609456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P04AtanUp = N3.frac (765163091) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12242609456 : Int) * 68719476736 = (765163091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P04AtanRatio) = q11EdgeS000G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P04AtanH0 : Rat := ((1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G010082P04AtanH1 : Rat := ((493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G010082P04AtanH2 : Rat := ((1224316595587533045124781903186132592719131412229864538303266178640604089893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082P04AtanH3 : Rat := ((144674711449925763052854788384602921659266225811199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082P04AtanH4 : Rat := ((13296835082384512023194711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P04AtanP1 : Rat := ((149881486267655397025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P04AtanP2 : Rat := ((22464459925801373355693369856610378850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P04AtanP3 : Rat := ((3367006641879293519784697461264735958285865300749697544390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P04AtanP4 : Rat := ((504651959757935844893515154719268956339841965618998697521649165861290296062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P04AtanP5 : Rat := ((75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P04AtanP6 : Rat := ((11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P04AtanH6_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 6 0 = q11EdgeS000G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P04AtanH5_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 5 1 = q11EdgeS000G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-149881486267655397025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH6)) = q11EdgeS000G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 5 0 q11EdgeS000G010082P04AtanH6 q11EdgeS000G010082P04AtanH5 q11EdgeS000G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be283736b7b3523a : q11EdgeS000G010082P04AtanH4 = N3.frac (13296835082384512023194711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanH4_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 4 2 = q11EdgeS000G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH4 = N3.frac (13296835082384512023194711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be283736b7b3523a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-149881486267655397025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-149881486267655397025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH5) = N3.frac (-149881486267655397025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-149881486267655397025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296835082384512023194711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH5)) = N3.frac (13296835082384512023194711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296835082384512023194711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296835082384512023194711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH5)) = q11EdgeS000G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 4 1 q11EdgeS000G010082P04AtanH5 q11EdgeS000G010082P04AtanH4 q11EdgeS000G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c778847bad17bd61 : q11EdgeS000G010082P04AtanH3 = N3.frac (144674711449925763052854788384602921659266225811199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanH3_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 3 3 = q11EdgeS000G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH3 = N3.frac (144674711449925763052854788384602921659266225811199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c778847bad17bd61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH4 = N3.frac (13296835082384512023194711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be283736b7b3523a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-149881486267655397025 : Int) * (13296835082384512023194711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1992949404803692758572864901299612381585134775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH4) = N3.frac (-1992949404803692758572864901299612381585134775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1992949404803692758572864901299612381585134775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144674711449925763052854788384602921659266225811199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH4)) = N3.frac (144674711449925763052854788384602921659266225811199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144674711449925763052854788384602921659266225811199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144674711449925763052854788384602921659266225811199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH4)) = q11EdgeS000G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 3 2 q11EdgeS000G010082P04AtanH4 q11EdgeS000G010082P04AtanH3 q11EdgeS000G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b59bade3925ee7b3 : q11EdgeS000G010082P04AtanH2 = N3.frac (1224316595587533045124781903186132592719131412229864538303266178640604089893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanH2_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 2 4 = q11EdgeS000G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH2 = N3.frac (1224316595587533045124781903186132592719131412229864538303266178640604089893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b59bade3925ee7b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH3 = N3.frac (144674711449925763052854788384602921659266225811199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c778847bad17bd61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-149881486267655397025 : Int) * (144674711449925763052854788384602921659266225811199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-21684060777459055288652965741987749862985660987879935001383771036282975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH3) = N3.frac (-21684060777459055288652965741987749862985660987879935001383771036282975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-21684060777459055288652965741987749862985660987879935001383771036282975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224316595587533045124781903186132592719131412229864538303266178640604089893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH3)) = N3.frac (1224316595587533045124781903186132592719131412229864538303266178640604089893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224316595587533045124781903186132592719131412229864538303266178640604089893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224316595587533045124781903186132592719131412229864538303266178640604089893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH3)) = q11EdgeS000G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 2 3 q11EdgeS000G010082P04AtanH3 q11EdgeS000G010082P04AtanH2 q11EdgeS000G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b59d74859cb0ccf : q11EdgeS000G010082P04AtanH1 = N3.frac (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanH1_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 1 5 = q11EdgeS000G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH1 = N3.frac (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b59d74859cb0ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH2 = N3.frac (1224316595587533045124781903186132592719131412229864538303266178640604089893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b59bade3925ee7b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-149881486267655397025 : Int) * (1224316595587533045124781903186132592719131412229864538303266178640604089893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-36700478201763088070736977481725285710719125654564482606626157413944845965829176692829940953665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH2) = N3.frac (-36700478201763088070736977481725285710719125654564482606626157413944845965829176692829940953665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-36700478201763088070736977481725285710719125654564482606626157413944845965829176692829940953665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH2)) = N3.frac (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH2)) = q11EdgeS000G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 1 4 q11EdgeS000G010082P04AtanH2 q11EdgeS000G010082P04AtanH1 q11EdgeS000G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc512f2ded2aa13e : q11EdgeS000G010082P04AtanH0 = N3.frac (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanH0_exact : hsum (-q11EdgeS000G010082P04AtanDown ^ 2) 0 6 = q11EdgeS000G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge8 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (-149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P04AtanH0 = N3.frac (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc512f2ded2aa13e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P04AtanH1 = N3.frac (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b59d74859cb0ccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-149881486267655397025 : Int) * (493376304819528465945179277147684813187514025538732225375159985249518811809362137878611412141395391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-73947973855594719044362177121146992569943087026854158773641249374886185723794647202424247694213312089032114815610111775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH1) = N3.frac (-73947973855594719044362177121146992569943087026854158773641249374886185723794647202424247694213312089032114815610111775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-73947973855594719044362177121146992569943087026854158773641249374886185723794647202424247694213312089032114815610111775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH1)) = N3.frac (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P04AtanDown ^ 2)) * q11EdgeS000G010082P04AtanH1)) = q11EdgeS000G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P04AtanDown ^ 2) 0 5 q11EdgeS000G010082P04AtanH1 q11EdgeS000G010082P04AtanH0 q11EdgeS000G010082P04AtanH1_exact hBridge33
theorem q11EdgeS000G010082P04AtanP0_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80fc013dfb943742 : q11EdgeS000G010082P04AtanP1 = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP1_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP1 = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80fc013dfb943742
  have hBridge2 : q11EdgeS000G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP0 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149881486267655397025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (149881486267655397025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP0 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 0 q11EdgeS000G010082P04AtanP0 q11EdgeS000G010082P04AtanP1 q11EdgeS000G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_def8d3a4bc3ff67c : q11EdgeS000G010082P04AtanP2 = N3.frac (22464459925801373355693369856610378850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP2_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP2 = N3.frac (22464459925801373355693369856610378850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_def8d3a4bc3ff67c
  have hBridge2 : q11EdgeS000G010082P04AtanP1 = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80fc013dfb943742
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149881486267655397025 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22464459925801373355693369856610378850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP1 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (22464459925801373355693369856610378850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22464459925801373355693369856610378850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22464459925801373355693369856610378850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP1 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 1 q11EdgeS000G010082P04AtanP1 q11EdgeS000G010082P04AtanP2 q11EdgeS000G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea87e51d4a690120 : q11EdgeS000G010082P04AtanP3 = N3.frac (3367006641879293519784697461264735958285865300749697544390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP3_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP3 = N3.frac (3367006641879293519784697461264735958285865300749697544390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea87e51d4a690120
  have hBridge2 : q11EdgeS000G010082P04AtanP2 = N3.frac (22464459925801373355693369856610378850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_def8d3a4bc3ff67c
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22464459925801373355693369856610378850625 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3367006641879293519784697461264735958285865300749697544390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP2 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (3367006641879293519784697461264735958285865300749697544390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3367006641879293519784697461264735958285865300749697544390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3367006641879293519784697461264735958285865300749697544390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP2 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 2 q11EdgeS000G010082P04AtanP2 q11EdgeS000G010082P04AtanP3 q11EdgeS000G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_974f36353d6cee84 : q11EdgeS000G010082P04AtanP4 = N3.frac (504651959757935844893515154719268956339841965618998697521649165861290296062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP4_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP4 = N3.frac (504651959757935844893515154719268956339841965618998697521649165861290296062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_974f36353d6cee84
  have hBridge2 : q11EdgeS000G010082P04AtanP3 = N3.frac (3367006641879293519784697461264735958285865300749697544390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea87e51d4a690120
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3367006641879293519784697461264735958285865300749697544390625 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (504651959757935844893515154719268956339841965618998697521649165861290296062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP3 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (504651959757935844893515154719268956339841965618998697521649165861290296062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504651959757935844893515154719268956339841965618998697521649165861290296062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (504651959757935844893515154719268956339841965618998697521649165861290296062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP3 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 3 q11EdgeS000G010082P04AtanP3 q11EdgeS000G010082P04AtanP4 q11EdgeS000G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14c9a44b84b45b4f : q11EdgeS000G010082P04AtanP5 = N3.frac (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP5_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP5 = N3.frac (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14c9a44b84b45b4f
  have hBridge2 : q11EdgeS000G010082P04AtanP4 = N3.frac (504651959757935844893515154719268956339841965618998697521649165861290296062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_974f36353d6cee84
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (504651959757935844893515154719268956339841965618998697521649165861290296062890625 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP4 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP4 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 4 q11EdgeS000G010082P04AtanP4 q11EdgeS000G010082P04AtanP5 q11EdgeS000G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3f2e5c3ee858ce2 : q11EdgeS000G010082P04AtanP6 = N3.frac (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanP6_exact : (q11EdgeS000G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P04AtanP6 = N3.frac (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3f2e5c3ee858ce2
  have hBridge2 : q11EdgeS000G010082P04AtanP5 = N3.frac (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14c9a44b84b45b4f
  have hBridge3 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12242609455 : Int) * (12242609455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (149881486267655397025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P04AtanDown ^ 2) = (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanDown) := pow_two q11EdgeS000G010082P04AtanDown
  have hBridge10 : (q11EdgeS000G010082P04AtanDown ^ 2) = N3.frac (149881486267655397025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75637985776404445373760204612296561594124869739034226750118790418065550472649726601961534603525390625 : Int) * (149881486267655397025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P04AtanP5 * (q11EdgeS000G010082P04AtanDown ^ 2)) = N3.frac (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P04AtanP5 * (q11EdgeS000G010082P04AtanDown ^ 2)) = q11EdgeS000G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P04AtanDown ^ 2) 5 q11EdgeS000G010082P04AtanP5 q11EdgeS000G010082P04AtanP6 q11EdgeS000G010082P04AtanP5_exact hBridge19
def q11EdgeS000G010082P04AtanSeries : QI := ⟨((344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Rat) / (9009 * 2 ^ 520)), ((344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G010082P04AtanShifted : QI := ⟨((344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Rat) / (9009 * 2 ^ 520)), ((344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G010082P04AtanPositive : QI := ⟨((4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G010082P04AtanValue : QI := ⟨((1714866722627 : Rat) / 1099511627776), ((1714866722629 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5d28d4e3ac97e05b : q11EdgeS000G010082P04AtanSeries.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc1da6f2c127dc1c : q11EdgeS000G010082P04AtanSeries.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanSeries_exact : atser q11EdgeS000G010082P04AtanRatio = q11EdgeS000G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P04AtanRatio q11EdgeS000G010082P04AtanDown q11EdgeS000G010082P04AtanUp q11EdgeS000G010082P04AtanH0 q11EdgeS000G010082P04AtanP6 q11EdgeS000G010082P04AtanSeries
    q11EdgeS000G010082P04AtanDown_exact q11EdgeS000G010082P04AtanUp_exact q11EdgeS000G010082P04AtanH0_exact q11EdgeS000G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04AtanDown = N3.frac (12242609455) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P04AtanUp = N3.frac (765163091) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G010082P04AtanH0 = N3.frac (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc512f2ded2aa13e
  have hBridge7 : q11EdgeS000G010082P04AtanP6 = N3.frac (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3f2e5c3ee858ce2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12242609455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12242609455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (12242609455 : Int) * (1789425217540372057912507624020966081917916171343625040232873292833293915871947153231141805575441303872991866062298402797793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (21907234087275190800417473400598664472722585053188863971529729976657867833247874787407910469383669422593018338592388045123659034932815 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) = N3.frac (21907234087275190800417473400598664472722585053188863971529729976657867833247874787407910469383669422593018338592388045123659034932815) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12242609455 : Int) * (11336733726459277122779839578443774607067436736560741027596369085249146265508844024827964298622525073690333142402587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) = N3.frac (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat)) = N3.frac (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((21907234087275190800417473400598664472722585053188863971529729976657867833247874787407910469383669422593018338592388045123659034932815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) - ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat))) = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((21907234087275190800417473400598664472722585053188863971529729976657867833247874787407910469383669422593018338592388045123659034932815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (138791203508367729775809659906438969190372710813632872286257724086740899100796514244479090470718568943135844271277783926234130859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (344294872017833135411128016452979217003420333778679168408183181129153019165336907700804607185132138520685627735675899719192555875981236294031863411020517897595 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) + ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat))) = N3.frac (344294872017833135411128016452979217003420333778679168408183181129153019165336907700804607185132138520685627735675899719192555875981236294031863411020517897595) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((765163091 : Int) * 1099511627776 - (12242609455 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P04AtanUp - q11EdgeS000G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((344294872017833135411128016452979217003420333778679168408183181129153019165336907700804607185132138520685627735675899719192555875981236294031863411020517897595 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) + ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P04AtanUp - q11EdgeS000G010082P04AtanDown)) = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P04AtanSeries.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d28d4e3ac97e05b
  have hBridge52 : q11EdgeS000G010082P04AtanSeries.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc1da6f2c127dc1c
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) - ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat))) = q11EdgeS000G010082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanH0) + ((q11EdgeS000G010082P04AtanDown * q11EdgeS000G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P04AtanUp - q11EdgeS000G010082P04AtanDown)) = q11EdgeS000G010082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f428c5c9e0877e28 : q11EdgeS000G010082P04AtanShifted.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f11b003f117decf4 : q11EdgeS000G010082P04AtanShifted.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanShifted_exact : atanS q11EdgeS000G010082P04AtanReduced = q11EdgeS000G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P04AtanReduced q11EdgeS000G010082P04AtanRatio q11EdgeS000G010082P04AtanIndex q11EdgeS000G010082P04AtanSeries q11EdgeS000G010082P04AtanShifted
    q11EdgeS000G010082P04AtanIndex_exact q11EdgeS000G010082P04AtanRatio_exact q11EdgeS000G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04AtanSeries.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d28d4e3ac97e05b
  have hBridge5 : q11EdgeS000G010082P04AtanSeries.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc1da6f2c127dc1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P04AtanSeries.lo) = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P04AtanSeries.hi) = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P04AtanShifted.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f428c5c9e0877e28
  have hBridge17 : q11EdgeS000G010082P04AtanShifted.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11b003f117decf4
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P04AtanSeries.lo) = q11EdgeS000G010082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P04AtanSeries.hi) = q11EdgeS000G010082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8762a1fbaec605f : q11EdgeS000G010082P04AtanPositive.lo = N3.frac (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a2d7c0bef205d6d : q11EdgeS000G010082P04AtanPositive.hi = N3.frac (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P04AtanPositive_exact : atanP q11EdgeS000G010082P04AtanMagnitude = q11EdgeS000G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P04AtanMagnitude q11EdgeS000G010082P04AtanReduced q11EdgeS000G010082P04AtanShifted q11EdgeS000G010082P04AtanPositive
    q11EdgeS000G010082P04AtanReduced_exact q11EdgeS000G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04AtanMagnitude = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (8281708064968663453171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8189494654118663453170 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P04AtanShifted.lo = N3.frac (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f428c5c9e0877e28
  have hBridge24 : q11EdgeS000G010082P04AtanShifted.hi = N3.frac (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11b003f117decf4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (344294872045956968100924790465496026446626969027168289075451906227243164214601881695831875656795976203184626903854780541665308141646327106926571573344886093179 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P04AtanShifted.hi) = N3.frac (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (344294872017833135411127824088371154405746864506490538083771883272575831470175918947599022962245984816716884887656507303256000689701076303023341650515146803845 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P04AtanShifted.lo) = N3.frac (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P04AtanPositive.lo = N3.frac (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8762a1fbaec605f
  have hBridge46 : q11EdgeS000G010082P04AtanPositive.hi = N3.frac (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a2d7c0bef205d6d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P04AtanShifted.hi) = q11EdgeS000G010082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P04AtanShifted.lo) = q11EdgeS000G010082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P04AtanValue_exact : atanI q11EdgeS000G010082P04AtanArgument = q11EdgeS000G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P04AtanArgument q11EdgeS000G010082P04AtanMagnitude q11EdgeS000G010082P04AtanPositive q11EdgeS000G010082P04AtanValue
    q11EdgeS000G010082P04AtanMagnitude_exact q11EdgeS000G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04AtanArgument = N3.frac (8281708064968663453171) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (8281708064968663453171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281708064968663453171 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P04AtanPositive.lo = N3.frac (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8762a1fbaec605f
  have hBridge10 : q11EdgeS000G010082P04AtanPositive.hi = N3.frac (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a2d7c0bef205d6d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714866722627 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1735529182127039738673396468478671945104033861448282991893029664730243816740488270426300376603542996178587539456928913040217114773470522070383928861071652800112748749737951232 rfl
  have hInt13 : (4599440078018038853605818396892517097311005298192577300610735566684616970626654964301644449689285105013065591057891352854436465408149886726405326656260624050828808439837405557 : Int) * 1099511627776 < ((1714866722627 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1213468416526594472021486129393312131127938957831914076952467528787563120440483036068037649572864058998646274273589954931986711648717628531359741644197185599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P04AtanPositive.lo) = N3.frac (1714866722627) 1099511627776 := root129_rdn_cert (1714866722627 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714866722629 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1735529198339345659580385338216534082956684611176113633531644560236239492492636044343781216714510862683046874475692835700063516712639000982331187220382738105878453218101428223 rfl
  have hInt17 : (4599440078020720951312079971797666226162567794880274561441388841173270623659674293945632033712057293182582926141184875064832799448339618174487707894964671959573877805547343499 : Int) * 1099511627776 ≤ (1714866722629 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1213468400314288551114497259655449993275288208104083435313852633281567444688335262150556809461896192494186939254826032272140309709549149619412483284886100294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G010082P04AtanPositive.hi) = N3.frac (1714866722629) 1099511627776 := root129_rup_cert (1714866722629 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P04AtanValue.lo = N3.frac (1714866722627) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P04AtanValue.hi = N3.frac (1714866722629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714866722627 : Int) * 1099511627776 = (1714866722627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P04AtanPositive.lo) = q11EdgeS000G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714866722629 : Int) * 1099511627776 = (1714866722629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P04AtanPositive.hi) = q11EdgeS000G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P04 : EV := ⟨⟨((-870507471715 : Rat) / 1099511627776), ((-54406716905 : Rat) / 68719476736)⟩, ⟨((277411429217 : Rat) / 549755813888), ((554822859179 : Rat) / 1099511627776)⟩, ⟨((1714866722627 : Rat) / 1099511627776), ((1714866722629 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P04AtU_exact : edge q11EdgeS000G010082P04U q11EdgeS000G010082Y = q11EdgeS000G010082P04 := by
  refine q11Edge082_exact q11EdgeS000G010082P04U q11EdgeS000G010082Y q11EdgeS000G010082P04LogArgument q11EdgeS000G010082P04AtanArgument q11EdgeS000G010082P04LogValue q11EdgeS000G010082P04AtanValue q11EdgeS000G010082P04
    q11EdgeS000G010082P04LogArgument_exact q11EdgeS000G010082P04AtanArgument_exact q11EdgeS000G010082P04LogValue_exact q11EdgeS000G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P04U = N3.frac (8281708064968663453171) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (8281708064968663453171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281708064968663453171 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P04LogValue.lo = N3.frac (277411429217) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G010082P04LogValue.hi = N3.frac (554822859179) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (277411429217 : Int) * (549755813888 : Int) = (277411429217 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) = N3.frac (277411429217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554822859179 : Int) * (1099511627776 : Int) = (554822859179 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) = N3.frac (554822859179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P04AtanValue.lo = N3.frac (1714866722627) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P04AtanValue.hi = N3.frac (1714866722629) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((277411429217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272344384671 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272344384671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281708064968663453171 : Int) * (-272344384671 : Int) * (2748957355355079806805616885760000 : Int) = (-2255476686978748739051142018741741 : Int) * 5000324300190331645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255476686978748739051142018741741) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1714866722627 : Int) * (8590491735484624396267552768 : Int) = (247083921322807097348359375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.lo) = N3.frac (247083921322807097348359375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255476686978748739051142018741741 : Int) * 8590491735484624396267552768 + (247083921322807097348359375 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (-2176409832155450467899667018741741 : Int) * 2748957355355079806805616885760000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.lo)) = N3.frac (-2176409832155450467899667018741741) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554822859179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544688768597 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544688768597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281708064968663453171 : Int) * (-544688768597 : Int) * (5497914710710159613611233771520000 : Int) = (-4510953367787624969700629764871087 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4510953367787624969700629764871087) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1714866722629 : Int) * (8590491735484624396267552768 : Int) = (247083921323095264257265625 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.hi) = N3.frac (247083921323095264257265625) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497914710710159613611233771520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4510953367787624969700629764871087 : Int) * 8590491735484624396267552768 + (247083921323095264257265625 : Int) * 5497914710710159613611233771520000) * (5497914710710159613611233771520000 : Int) = (-4352819658140844000575979764871087 : Int) * 5497914710710159613611233771520000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.hi)) = N3.frac (-4352819658140844000575979764871087) (5497914710710159613611233771520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-870507471715 : Int) * 2748957355355079806805616885760000 ≤ (-2176409832155450467899667018741741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1573048073504486058736840012201984 rfl
  have hInt80 : (-2176409832155450467899667018741741 : Int) * 1099511627776 < ((-870507471715 : Int)+1) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1175909281850593748068776873558015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.lo))) = N3.frac (-870507471715) 1099511627776 := root129_rdn_cert (-870507471715 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497914710710159613611233771520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-870507470480 : Int)-1) * 5497914710710159613611233771520000 < (-4352819658140844000575979764871087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2768687448700055331990088332607487 rfl
  have hInt84 : (-4352819658140844000575979764871087 : Int) * 1099511627776 ≤ (-870507470480 : Int) * 5497914710710159613611233771520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2729227262010104281621145438912512 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.hi))) = N3.frac (-870507470480) 1099511627776 := root129_rup_cert (-870507470480 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P04.g.lo = N3.frac (-870507471715) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-870507471715 : Int) * 1099511627776 = (-870507471715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.lo))) = q11EdgeS000G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P04.g.hi = N3.frac (-54406716905) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-870507470480 : Int) * 68719476736 = (-54406716905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P04AtanValue.hi))) = q11EdgeS000G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P04.l.lo = N3.frac (277411429217) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277411429217 : Int) * 549755813888 = (277411429217 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.lo) = q11EdgeS000G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P04.l.hi = N3.frac (554822859179) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554822859179 : Int) * 1099511627776 = (554822859179 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P04LogValue.hi) = q11EdgeS000G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P04.a.lo = N3.frac (1714866722627) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714866722627 : Int) * 1099511627776 = (1714866722627 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P04AtanValue.lo = q11EdgeS000G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P04.a.hi = N3.frac (1714866722629) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714866722629 : Int) * 1099511627776 = (1714866722629 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P04AtanValue.hi = q11EdgeS000G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P04_exact : edge (q11EdgeS000G010082X - pinnedEdge 4) q11EdgeS000G010082Y = q11EdgeS000G010082P04 := by
  rw [q11EdgeS000G010082P04U_exact]
  exact q11EdgeS000G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
