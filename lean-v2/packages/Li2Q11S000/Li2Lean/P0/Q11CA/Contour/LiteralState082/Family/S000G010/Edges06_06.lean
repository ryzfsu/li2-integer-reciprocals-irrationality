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
def q11EdgeS000G010082P06U : Rat := ((7031626989921080541921 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082P06LogArgument : Rat := ((49452281438527186614799788376443483038370241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082P06AtanArgument : Rat := ((7031626989921080541921 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082P06U_exact : q11EdgeS000G010082X - pinnedEdge 6 = q11EdgeS000G010082P06U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (32 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (7031626989921080541921 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 6) = N3.frac (7031626989921080541921) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P06U = N3.frac (7031626989921080541921) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031626989921080541921 : Int) * 5000324300190331645000 = (7031626989921080541921 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 6) = q11EdgeS000G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P06LogArgument_exact : q11EdgeS000G010082P06U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P06LogArgument := by
  have hBridge1 : q11EdgeS000G010082P06U = N3.frac (7031626989921080541921) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031626989921080541921 : Int) * (7031626989921080541921 : Int) * (25003243107073929899141173135088406025000000 : Int) = (49443778125386595717077288376443483038370241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082P06U * q11EdgeS000G010082P06U) = N3.frac (49443778125386595717077288376443483038370241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06U ^ 2) = (q11EdgeS000G010082P06U * q11EdgeS000G010082P06U) := pow_two q11EdgeS000G010082P06U
  have hBridge8 : (q11EdgeS000G010082P06U ^ 2) = N3.frac (49443778125386595717077288376443483038370241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49443778125386595717077288376443483038370241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P06U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P06LogArgument = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 = (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P06U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P06AtanArgument_exact : q11EdgeS000G010082P06U / q11EdgeS000G010082Y = q11EdgeS000G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P06U = N3.frac (7031626989921080541921) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031626989921080541921 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (7031626989921080541921 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P06U / q11EdgeS000G010082Y) = N3.frac (7031626989921080541921) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P06AtanArgument = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031626989921080541921 : Int) * 92213410850000000000 = (7031626989921080541921 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P06U / q11EdgeS000G010082Y) = q11EdgeS000G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P06LogK : Int := 1
def q11EdgeS000G010082P06LogDown : Rat := ((1087326116633 : Rat) / 1099511627776)
def q11EdgeS000G010082P06LogUp : Rat := ((543663058317 : Rat) / 549755813888)
def q11EdgeS000G010082P06LogY : Rat := ((-12185511143 : Rat) / 2186837744409)
theorem q11EdgeS000G010082P06LogK_exact : logRed q11EdgeS000G010082P06LogArgument = q11EdgeS000G010082P06LogK := by
  have hBridge1 : q11EdgeS000G010082P06LogArgument = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1719343759005306152416160759726353790823361 : Int) * 49452281438527186614799788376443483038370241 + (-3400577720889743834329585432517093253379638 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P06LogArgument.num = (49452281438527186614799788376443483038370241 : Int) ∧ q11EdgeS000G010082P06LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (1719343759005306152416160759726353790823361) (-3400577720889743834329585432517093253379638) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49452281438527186614799788376443483038370241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49452281438527186614799788376443483038370241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49452281438527186614799788376443483038370241 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49452281438527186614799788376443483038370241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P06LogArgument / pow2z (1 : Int)) = N3.frac (49452281438527186614799788376443483038370241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50006486214147859798282346270176812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50006486214147859798282346270176812049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49452281438527186614799788376443483038370241 : Int) * 3 ≤ (4 : Int) * 50006486214147859798282346270176812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51669100541009879348730019951376799084889277 rfl
  have hBridge42 : (q11EdgeS000G010082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50006486214147859798282346270176812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50006486214147859798282346270176812049999999 rfl
  have hInt45 : (2 : Int) * 50006486214147859798282346270176812050000000 ≤ (49452281438527186614799788376443483038370241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48343871887285840247834672588976825015110723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49452281438527186614799788376443483038370241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G010082P06LogDown_exact : rdn (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK) = q11EdgeS000G010082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogArgument = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50006486214147859798282346270176812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49452281438527186614799788376443483038370241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK) = N3.frac (49452281438527186614799788376443483038370241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50006486214147859798282346270176812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087326116633 : Int) * 50006486214147859798282346270176812050000000 ≤ (49452281438527186614799788376443483038370241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20855417133752116492533420575090120417414016 rfl
  have hInt18 : (49452281438527186614799788376443483038370241 : Int) * 1099511627776 < ((1087326116633 : Int)+1) * 50006486214147859798282346270176812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29151069080395743305748925695086691632585983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK)) = N3.frac (1087326116633) 1099511627776 := root129_rdn_cert (1087326116633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P06LogDown = N3.frac (1087326116633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087326116633 : Int) * 1099511627776 = (1087326116633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK)) = q11EdgeS000G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P06LogUp_exact : rup (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK) = q11EdgeS000G010082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogArgument = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50006486214147859798282346270176812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49452281438527186614799788376443483038370241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (49452281438527186614799788376443483038370241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK) = N3.frac (49452281438527186614799788376443483038370241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50006486214147859798282346270176812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087326116634 : Int)-1) * 50006486214147859798282346270176812050000000 < (49452281438527186614799788376443483038370241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20855417133752116492533420575090120417414015 rfl
  have hInt18 : (49452281438527186614799788376443483038370241 : Int) * 1099511627776 ≤ (1087326116634 : Int) * 50006486214147859798282346270176812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29151069080395743305748925695086691632585984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK)) = N3.frac (1087326116634) 1099511627776 := root129_rup_cert (1087326116634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P06LogUp = N3.frac (543663058317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087326116634 : Int) * 549755813888 = (543663058317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P06LogArgument / pow2z q11EdgeS000G010082P06LogK)) = q11EdgeS000G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P06LogY_exact : logCoordinate q11EdgeS000G010082P06LogDown = q11EdgeS000G010082P06LogY := by
  have hBridge1 : q11EdgeS000G010082P06LogDown = N3.frac (1087326116633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087326116633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12185511143 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P06LogDown - (1 : Rat)) = N3.frac (-12185511143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087326116633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186837744409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P06LogDown + (1 : Rat)) = N3.frac (2186837744409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12185511143 : Int) * 1099511627776 * (2186837744409 : Int) = (-12185511143 : Int) * 1099511627776 * (2186837744409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P06LogDown - (1 : Rat)) / (q11EdgeS000G010082P06LogDown + (1 : Rat))) = N3.frac (-12185511143) (2186837744409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P06LogDown = ((q11EdgeS000G010082P06LogDown - (1 : Rat)) / (q11EdgeS000G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P06LogDown = N3.frac (-12185511143) (2186837744409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt23 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12185511143 : Int) * 2186837744409 = (-12185511143 : Int) * 2186837744409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P06LogDown = q11EdgeS000G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P06LogH0 : Rat := ((963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372 : Rat) / 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385)
def q11EdgeS000G010082P06LogH1 : Rat := ((67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363 : Rat) / 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585)
def q11EdgeS000G010082P06LogH2 : Rat := ((8421699168363970399202117860506225753781176462638851598815198493493192475232 : Rat) / 42107561949231280957960258979104390466576973052212669006716076054586813240785)
def q11EdgeS000G010082P06LogH3 : Rat := ((251576121750009590537359174498455917664742925045335 : Rat) / 1760990323960818711899246012012662589559811028045997)
def q11EdgeS000G010082P06LogH4 : Rat := ((5845132100469624056983348 : Rat) / 52604852524090270918352091)
def q11EdgeS000G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P06LogP1 : Rat := ((148486681816177166449 : Rat) / 4782259320371842810759281)
def q11EdgeS000G010082P06LogP2 : Rat := ((22048294676778638774138298570718651269601 : Rat) / 22870004207283359894795402753411202461815727636961)
def q11EdgeS000G010082P06LogP3 : Rat := ((3273878116260142517595464303640575740918584119098920550816849 : Rat) / 109370290777224106384312360984686728484615514421331607809652145596329385041)
def q11EdgeS000G010082P06LogP4 : Rat := ((486127298154065259253327508069540488898008510230206154004693465188439129186699201 : Rat) / 523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521)
def q11EdgeS000G010082P06LogP5 : Rat := ((72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249 : Rat) / 2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401)
def q11EdgeS000G010082P06LogP6 : Rat := ((10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801 : Rat) / 11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681)
theorem q11EdgeS000G010082P06LogH6_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 6 0 = q11EdgeS000G010082P06LogH6 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P06LogH5_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 5 1 = q11EdgeS000G010082P06LogH5 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782259320371842810759281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH6)) = q11EdgeS000G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 5 0 q11EdgeS000G010082P06LogH6 q11EdgeS000G010082P06LogH5 q11EdgeS000G010082P06LogH6_exact hBridge32
theorem q11EdgeS000G010082P06LogH4_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 4 2 = q11EdgeS000G010082P06LogH4 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH4 = N3.frac (5845132100469624056983348) (52604852524090270918352091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (1 : Int) * (52604852524090270918352091 : Int) = (148486681816177166449 : Int) * 4782259320371842810759281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH5) = N3.frac (148486681816177166449) (52604852524090270918352091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52604852524090270918352091 + (148486681816177166449 : Int) * 9) * (52604852524090270918352091 : Int) = (5845132100469624056983348 : Int) * 9 * 52604852524090270918352091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH5)) = N3.frac (5845132100469624056983348) (52604852524090270918352091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5845132100469624056983348 : Int) * 52604852524090270918352091 = (5845132100469624056983348 : Int) * 52604852524090270918352091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH5)) = q11EdgeS000G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 4 1 q11EdgeS000G010082P06LogH5 q11EdgeS000G010082P06LogH4 q11EdgeS000G010082P06LogH5_exact hBridge32
theorem q11EdgeS000G010082P06LogH3_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 3 3 = q11EdgeS000G010082P06LogH3 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH3 = N3.frac (251576121750009590537359174498455917664742925045335) (1760990323960818711899246012012662589559811028045997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH4 = N3.frac (5845132100469624056983348) (52604852524090270918352091) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52604852524090270918352091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251570046280116958842749430287523227079973004006571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (5845132100469624056983348 : Int) * (251570046280116958842749430287523227079973004006571 : Int) = (867924270375956372820601561812940681417291252 : Int) * 4782259320371842810759281 * 52604852524090270918352091 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH4) = N3.frac (867924270375956372820601561812940681417291252) (251570046280116958842749430287523227079973004006571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251570046280116958842749430287523227079973004006571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1760990323960818711899246012012662589559811028045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251570046280116958842749430287523227079973004006571 + (867924270375956372820601561812940681417291252 : Int) * 7) * (1760990323960818711899246012012662589559811028045997 : Int) = (251576121750009590537359174498455917664742925045335 : Int) * 7 * 251570046280116958842749430287523227079973004006571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH4)) = N3.frac (251576121750009590537359174498455917664742925045335) (1760990323960818711899246012012662589559811028045997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760990323960818711899246012012662589559811028045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1760990323960818711899246012012662589559811028045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251576121750009590537359174498455917664742925045335 : Int) * 1760990323960818711899246012012662589559811028045997 = (251576121750009590537359174498455917664742925045335 : Int) * 1760990323960818711899246012012662589559811028045997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH4)) = q11EdgeS000G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 3 2 q11EdgeS000G010082P06LogH4 q11EdgeS000G010082P06LogH3 q11EdgeS000G010082P06LogH4_exact hBridge32
theorem q11EdgeS000G010082P06LogH2_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 2 4 = q11EdgeS000G010082P06LogH2 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH2 = N3.frac (8421699168363970399202117860506225753781176462638851598815198493493192475232) (42107561949231280957960258979104390466576973052212669006716076054586813240785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH3 = N3.frac (251576121750009590537359174498455917664742925045335) (1760990323960818711899246012012662589559811028045997) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1760990323960818711899246012012662589559811028045997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8421512389846256191592051795820878093315394610442533801343215210917362648157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (251576121750009590537359174498455917664742925045335 : Int) * (8421512389846256191592051795820878093315394610442533801343215210917362648157 : Int) = (37355703542841522013212937069532093156370439263559494396656515165965415 : Int) * 4782259320371842810759281 * 1760990323960818711899246012012662589559811028045997 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH3) = N3.frac (37355703542841522013212937069532093156370439263559494396656515165965415) (8421512389846256191592051795820878093315394610442533801343215210917362648157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8421512389846256191592051795820878093315394610442533801343215210917362648157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42107561949231280957960258979104390466576973052212669006716076054586813240785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8421512389846256191592051795820878093315394610442533801343215210917362648157 + (37355703542841522013212937069532093156370439263559494396656515165965415 : Int) * 5) * (42107561949231280957960258979104390466576973052212669006716076054586813240785 : Int) = (8421699168363970399202117860506225753781176462638851598815198493493192475232 : Int) * 5 * 8421512389846256191592051795820878093315394610442533801343215210917362648157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH3)) = N3.frac (8421699168363970399202117860506225753781176462638851598815198493493192475232) (42107561949231280957960258979104390466576973052212669006716076054586813240785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42107561949231280957960258979104390466576973052212669006716076054586813240785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42107561949231280957960258979104390466576973052212669006716076054586813240785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8421699168363970399202117860506225753781176462638851598815198493493192475232 : Int) * 42107561949231280957960258979104390466576973052212669006716076054586813240785 = (8421699168363970399202117860506225753781176462638851598815198493493192475232 : Int) * 42107561949231280957960258979104390466576973052212669006716076054586813240785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH3)) = q11EdgeS000G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 2 3 q11EdgeS000G010082P06LogH3 q11EdgeS000G010082P06LogH2 q11EdgeS000G010082P06LogH3_exact hBridge32
theorem q11EdgeS000G010082P06LogH1_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 1 5 = q11EdgeS000G010082P06LogH1 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH1 = N3.frac (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363) (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH2 = N3.frac (8421699168363970399202117860506225753781176462638851598815198493493192475232) (42107561949231280957960258979104390466576973052212669006716076054586813240785) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42107561949231280957960258979104390466576973052212669006716076054586813240785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (8421699168363970399202117860506225753781176462638851598815198493493192475232 : Int) * (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) = (1250510164764424728480972672801486367843395673657193328429843367795406278756141783297822373891168 : Int) * 4782259320371842810759281 * 42107561949231280957960258979104390466576973052212669006716076054586813240785 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH2) = N3.frac (1250510164764424728480972672801486367843395673657193328429843367795406278756141783297822373891168) (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 + (1250510164764424728480972672801486367843395673657193328429843367795406278756141783297822373891168 : Int) * 3) * (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) = (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363 : Int) * 3 * 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH2)) = N3.frac (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363) (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363 : Int) * 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 = (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363 : Int) * 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH2)) = q11EdgeS000G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 1 4 q11EdgeS000G010082P06LogH2 q11EdgeS000G010082P06LogH1 q11EdgeS000G010082P06LogH2_exact hBridge32
theorem q11EdgeS000G010082P06LogH0_exact : hsum (q11EdgeS000G010082P06LogY ^ 2) 0 6 = q11EdgeS000G010082P06LogH0 := by
  have hBridge1 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt2 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge6 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge8 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P06LogH0 = N3.frac (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372) (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P06LogH1 = N3.frac (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363) (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585) := rfl
  have hInt19 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148486681816177166449 : Int) * (67124344040113449220117376068711923941656446431898802666103484357698101572359800586250441539082716363 : Int) * (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) = (9967071115603933856564883379843110418171224580887307379985378801546156425352419428389395879723498742049919134783306904987 : Int) * 4782259320371842810759281 * 201369280589846054386166685288117367365865809108675436418325163542990918498243133333401431150126475585 := rfl
  have hBridge23 : ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH1) = N3.frac (9967071115603933856564883379843110418171224580887307379985378801546156425352419428389395879723498742049919134783306904987) (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 + (9967071115603933856564883379843110418171224580887307379985378801546156425352419428389395879723498742049919134783306904987 : Int) * 1) * (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) = (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372 : Int) * 1 * 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH1)) = N3.frac (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372) (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372 : Int) * 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 = (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372 : Int) * 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P06LogY ^ 2) * q11EdgeS000G010082P06LogH1)) = q11EdgeS000G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 0 5 q11EdgeS000G010082P06LogH1 q11EdgeS000G010082P06LogH0 q11EdgeS000G010082P06LogH1_exact hBridge32
theorem q11EdgeS000G010082P06LogP0_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P06LogP0 := by
  have hBridge1 : q11EdgeS000G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P06LogP1_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P06LogP1 := by
  have hBridge1 : q11EdgeS000G010082P06LogP1 = N3.frac (148486681816177166449) (4782259320371842810759281) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (148486681816177166449 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 1 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP0 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148486681816177166449 : Int) * 4782259320371842810759281 = (148486681816177166449 : Int) * 4782259320371842810759281 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP0 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 0 q11EdgeS000G010082P06LogP0 q11EdgeS000G010082P06LogP1 q11EdgeS000G010082P06LogP0_exact hBridge19
theorem q11EdgeS000G010082P06LogP2_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P06LogP2 := by
  have hBridge1 : q11EdgeS000G010082P06LogP2 = N3.frac (22048294676778638774138298570718651269601) (22870004207283359894795402753411202461815727636961) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP1 = N3.frac (148486681816177166449) (4782259320371842810759281) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22870004207283359894795402753411202461815727636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148486681816177166449 : Int) * (148486681816177166449 : Int) * (22870004207283359894795402753411202461815727636961 : Int) = (22048294676778638774138298570718651269601 : Int) * 4782259320371842810759281 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP1 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (22048294676778638774138298570718651269601) (22870004207283359894795402753411202461815727636961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22870004207283359894795402753411202461815727636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22870004207283359894795402753411202461815727636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22048294676778638774138298570718651269601 : Int) * 22870004207283359894795402753411202461815727636961 = (22048294676778638774138298570718651269601 : Int) * 22870004207283359894795402753411202461815727636961 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP1 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 1 q11EdgeS000G010082P06LogP1 q11EdgeS000G010082P06LogP2 q11EdgeS000G010082P06LogP1_exact hBridge19
theorem q11EdgeS000G010082P06LogP3_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P06LogP3 := by
  have hBridge1 : q11EdgeS000G010082P06LogP3 = N3.frac (3273878116260142517595464303640575740918584119098920550816849) (109370290777224106384312360984686728484615514421331607809652145596329385041) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP2 = N3.frac (22048294676778638774138298570718651269601) (22870004207283359894795402753411202461815727636961) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (22870004207283359894795402753411202461815727636961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109370290777224106384312360984686728484615514421331607809652145596329385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22048294676778638774138298570718651269601 : Int) * (148486681816177166449 : Int) * (109370290777224106384312360984686728484615514421331607809652145596329385041 : Int) = (3273878116260142517595464303640575740918584119098920550816849 : Int) * 22870004207283359894795402753411202461815727636961 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP2 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (3273878116260142517595464303640575740918584119098920550816849) (109370290777224106384312360984686728484615514421331607809652145596329385041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109370290777224106384312360984686728484615514421331607809652145596329385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109370290777224106384312360984686728484615514421331607809652145596329385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3273878116260142517595464303640575740918584119098920550816849 : Int) * 109370290777224106384312360984686728484615514421331607809652145596329385041 = (3273878116260142517595464303640575740918584119098920550816849 : Int) * 109370290777224106384312360984686728484615514421331607809652145596329385041 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP2 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 2 q11EdgeS000G010082P06LogP2 q11EdgeS000G010082P06LogP3 q11EdgeS000G010082P06LogP2_exact hBridge19
theorem q11EdgeS000G010082P06LogP4_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P06LogP4 := by
  have hBridge1 : q11EdgeS000G010082P06LogP4 = N3.frac (486127298154065259253327508069540488898008510230206154004693465188439129186699201) (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP3 = N3.frac (3273878116260142517595464303640575740918584119098920550816849) (109370290777224106384312360984686728484615514421331607809652145596329385041) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (109370290777224106384312360984686728484615514421331607809652145596329385041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3273878116260142517595464303640575740918584119098920550816849 : Int) * (148486681816177166449 : Int) * (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 : Int) = (486127298154065259253327508069540488898008510230206154004693465188439129186699201 : Int) * 109370290777224106384312360984686728484615514421331607809652145596329385041 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP3 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (486127298154065259253327508069540488898008510230206154004693465188439129186699201) (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486127298154065259253327508069540488898008510230206154004693465188439129186699201 : Int) * 523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 = (486127298154065259253327508069540488898008510230206154004693465188439129186699201 : Int) * 523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP3 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 3 q11EdgeS000G010082P06LogP3 q11EdgeS000G010082P06LogP4 q11EdgeS000G010082P06LogP3_exact hBridge19
theorem q11EdgeS000G010082P06LogP5_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P06LogP5 := by
  have hBridge1 : q11EdgeS000G010082P06LogP5 = N3.frac (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249) (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP4 = N3.frac (486127298154065259253327508069540488898008510230206154004693465188439129186699201) (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486127298154065259253327508069540488898008510230206154004693465188439129186699201 : Int) * (148486681816177166449 : Int) * (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 : Int) = (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249 : Int) * 523037092441158582821212169579525629521729374308247886800844580631145242852579567099743977013315521 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP4 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249) (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249 : Int) * 2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 = (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249 : Int) * 2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP4 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 4 q11EdgeS000G010082P06LogP4 q11EdgeS000G010082P06LogP5 q11EdgeS000G010082P06LogP4_exact hBridge19
theorem q11EdgeS000G010082P06LogP6_exact : (q11EdgeS000G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P06LogP6 := by
  have hBridge1 : q11EdgeS000G010082P06LogP6 = N3.frac (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801) (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681) := rfl
  have hBridge2 : q11EdgeS000G010082P06LogP5 = N3.frac (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249) (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401) := rfl
  have hBridge3 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hInt4 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge8 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge10 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge9.trans hBridge8
  have hInt11 : (2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72183429443160577744824311426858207402366369468092586192709278532893192127790463994559088771472307249 : Int) * (148486681816177166449 : Int) * (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 : Int) = (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801 : Int) * 2501299010226919766879416085346779513624877568682277615634852881053514542878600715450948196803095731383173077355901232100401 * 4782259320371842810759281 := rfl
  have hBridge15 : (q11EdgeS000G010082P06LogP5 * (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801) (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801 : Int) * 11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 = (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801 : Int) * 11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 := rfl
  have hBridge19 : (q11EdgeS000G010082P06LogP5 * (q11EdgeS000G010082P06LogY ^ 2)) = q11EdgeS000G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06LogY ^ 2) 5 q11EdgeS000G010082P06LogP5 q11EdgeS000G010082P06LogP6 q11EdgeS000G010082P06LogP5_exact hBridge19
def q11EdgeS000G010082P06LogPositive : QI := ⟨((749869846637 : Rat) / 1099511627776), ((749869846639 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P06LogPositive_exact : logPos q11EdgeS000G010082P06LogArgument q11EdgeS000G010082P06LogK = q11EdgeS000G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P06LogArgument q11EdgeS000G010082P06LogK q11EdgeS000G010082P06LogDown q11EdgeS000G010082P06LogUp q11EdgeS000G010082P06LogY q11EdgeS000G010082P06LogH0 q11EdgeS000G010082P06LogP6 q11EdgeS000G010082P06LogPositive
    q11EdgeS000G010082P06LogDown_exact q11EdgeS000G010082P06LogUp_exact q11EdgeS000G010082P06LogY_exact q11EdgeS000G010082P06LogH0_exact q11EdgeS000G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06LogDown = N3.frac (1087326116633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P06LogUp = N3.frac (543663058317) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P06LogY = N3.frac (-12185511143) (2186837744409) := rfl
  have hBridge7 : q11EdgeS000G010082P06LogH0 = N3.frac (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372) (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385) := rfl
  have hBridge8 : q11EdgeS000G010082P06LogP6 = N3.frac (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801) (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087326116633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087326116632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186837744409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186837744408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12185511143 : Int) * 1 < (0 : Int) * 2186837744409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12185511142 rfl
  have hBridge16 : q11EdgeS000G010082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P06LogY) = N3.frac (12185511143) (2186837744409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12185511143) (2186837744409))
  have hInt18 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12185511143 : Int) * (963010086008479714182431757741889955855996035167257769326798344584404645164686627868043445165071580081263684701156757665559372 : Int) * (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) = (-11734770133877717949659477318800876574963017789894439416885024836447216507675249973989137734667089213472855475447184295523424394834082196 : Int) * 2186837744409 * 963000118937364110248575192858510112745577863942676882019418359205603099008261275448615055769191856582521634782021974358654385 := rfl
  have hBridge22 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0) = N3.frac (-11734770133877717949659477318800876574963017789894439416885024836447216507675249973989137734667089213472855475447184295523424394834082196) (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11734770133877717949659477318800876574963017789894439416885024836447216507675249973989137734667089213472855475447184295523424394834082196 : Int) * (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) = (-23469540267755435899318954637601753149926035579788878833770049672894433015350499947978275469334178426945710950894368591046848789668164392 : Int) * 1 * 2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) = N3.frac (-23469540267755435899318954637601753149926035579788878833770049672894433015350499947978275469334178426945710950894368591046848789668164392) (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26158648045021337379642247095877499619854184731950713407548108409113786056573319064751694859596062444818872538354192126149678942548451869501059725224973267481529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12185511143 : Int) * (10718277920127059246861545178557026550487677580499743774301061482803619441958803254824655160342485213415970805361142288801 : Int) * (26158648045021337379642247095877499619854184731950713407548108409113786056573319064751694859596062444818872538354192126149678942548451869501059725224973267481529 : Int) = (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 2186837744409 * 11961860504694552424563500287852644636868153980184658103126549678271433400941109238403002971531496590751403471631715218032338579561861353377234571681 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) = N3.frac (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543) (26158648045021337379642247095877499619854184731950713407548108409113786056573319064751694859596062444818872538354192126149678942548451869501059725224973267481529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186837744409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12185511143 : Int) * (-12185511143 : Int) * (4782259320371842810759281 : Int) = (148486681816177166449 : Int) * 2186837744409 * 2186837744409 := rfl
  have hBridge37 : (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) = N3.frac (148486681816177166449) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P06LogY ^ 2) = (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogY) := pow_two q11EdgeS000G010082P06LogY
  have hBridge39 : (q11EdgeS000G010082P06LogY ^ 2) = N3.frac (148486681816177166449) (4782259320371842810759281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782259320371842810759281 - (148486681816177166449 : Int) * 1) * (4782259320371842810759281 : Int) = (4782110833690026633592832 : Int) * 1 * 4782259320371842810759281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2)) = N3.frac (4782110833690026633592832) (4782259320371842810759281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26158648045021337379642247095877499619854184731950713407548108409113786056573319064751694859596062444818872538354192126149678942548451869501059725224973267481529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782259320371842810759281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26157835832510724209292813546307900649855867476345318667032143040007704822984319571908274357088567950399081992210547404998589080420716896609802853204709225791488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782110833690026633592832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 4782259320371842810759281 * (26157835832510724209292813546307900649855867476345318667032143040007704822984319571908274357088567950399081992210547404998589080420716896609802853204709225791488 : Int) = (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 26158648045021337379642247095877499619854184731950713407548108409113786056573319064751694859596062444818872538354192126149678942548451869501059725224973267481529 * (4782110833690026633592832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))) = N3.frac (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543) (26157835832510724209292813546307900649855867476345318667032143040007704822984319571908274357088567950399081992210547404998589080420716896609802853204709225791488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26157835832510724209292813546307900649855867476345318667032143040007704822984319571908274357088567950399081992210547404998589080420716896609802853204709225791488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * (13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 : Int) = (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 1 * 26157835832510724209292813546307900649855867476345318667032143040007704822984319571908274357088567950399081992210547404998589080420716896609802853204709225791488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2)))) = N3.frac (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543) (13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G010082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G010082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G010082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543663058317 : Int) * 1099511627776 - (1087326116633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087326116633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087326116633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087326116633 : Int) = (1 : Int) * 1099511627776 * (1087326116633 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) / q11EdgeS000G010082P06LogDown) = N3.frac (1) (1087326116633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23469540267755435899318954637601753149926035579788878833770049672894433015350499947978275469334178426945710950894368591046848789668164392 : Int) * 13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 - (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465) * (5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440 : Int) = (-56116971388078799235850483396173616943740618270709811611045777705909706826383871378550599207084931980958868109295842099672050836574666832198186477455751884093127 : Int) * 2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 * 13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) = N3.frac (-56116971388078799235850483396173616943740618270709811611045777705909706826383871378550599207084931980958868109295842099672050836574666832198186477455751884093127) (5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56116971388078799235850483396173616943740618270709811611045777705909706826383871378550599207084931980958868109295842099672050836574666832198186477455751884093127 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440) * (480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000 : Int) = (327505572682042548227333501601796286379324231669445040112332693945901309151951114013950265280322176609224216022245281700880255862395241306858240820965918099929363650429256772073 : Int) * 5035383397758314410288866607664270875097254489196473843403687535201483178424481517592342813739549330451823283500530375462228397980988002597387049241906525964861440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogK : Rat) * L2.lo)) = N3.frac (327505572682042548227333501601796286379324231669445040112332693945901309151951114013950265280322176609224216022245281700880255862395241306858240820965918099929363650429256772073) (480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23469540267755435899318954637601753149926035579788878833770049672894433015350499947978275469334178426945710950894368591046848789668164392 : Int) * 13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 + (130607695029479144428452546551504571691914447241370907270390461735431607590720438808610503967485805264393045342890883499393109609543 : Int) * 2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465) * (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) = (-18705657129359599745283494431868563923680559020267116922129085834378527483509424260116647890267531378701376742221918014902660260997340639390735394307685828248339 : Int) * 2105925007962584056807943375056736420036855778073683804348853853583304822109726392458990798141217262161692630980160214790752589681797083465 * 13078917916255362104646406773153950324927933738172659333516071520003852411492159785954137178544283975199540996105273702499294540210358448304901426602354612895744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) = N3.frac (-18705657129359599745283494431868563923680559020267116922129085834378527483509424260116647890267531378701376742221918014902660260997340639390735394307685828248339) (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087326116633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18705657129359599745283494431868563923680559020267116922129085834378527483509424260116647890267531378701376742221918014902660260997340639390735394307685828248339 : Int) * 1087326116633 + (1 : Int) * 1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480) * (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) = (-18705657127815940389630743393465812273736913995234512816487254441452969744633884356533010970097815922841073257530269483435740231580104525315321972229331505365779 : Int) * 1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 * 1087326116633 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) / q11EdgeS000G010082P06LogDown)) = N3.frac (-18705657127815940389630743393465812273736913995234512816487254441452969744633884356533010970097815922841073257530269483435740231580104525315321972229331505365779) (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18705657127815940389630743393465812273736913995234512816487254441452969744633884356533010970097815922841073257530269483435740231580104525315321972229331505365779 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480) * (160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000 : Int) = (109168524227494730904014529367115844802782745309285181930700141199141228449791234942343145470333322917047084380717699306095085307343941024701319256769826594864797631593290647389 : Int) * 1678461132586104803429622202554756958365751496398824614467895845067161059474827172530780937913183110150607761166843458487409465993662667532462349747302175321620480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) / q11EdgeS000G010082P06LogDown)) + ((q11EdgeS000G010082P06LogK : Rat) * L2.hi)) = N3.frac (109168524227494730904014529367115844802782745309285181930700141199141228449791234942343145470333322917047084380717699306095085307343941024701319256769826594864797631593290647389) (160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749869846637 : Int) * 480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000 ≤ (327505572682042548227333501601796286379324231669445040112332693945901309151951114013950265280322176609224216022245281700880255862395241306858240820965918099929363650429256772073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148062950135855365414766879316367731048530552240924866359285945920976322575151963180994483834488524510124510718075719068423331454080961955634267347620377775317554595855647899648 rfl
  have hInt115 : (327505572682042548227333501601796286379324231669445040112332693945901309151951114013950265280322176609224216022245281700880255862395241306858240820965918099929363650429256772073 : Int) * 1099511627776 < ((749869846637 : Int)+1) * 480211581970054093388449345365931594381070565147063621845597032089374845354507591017946511625246937794859245634129560037825431631182480106104569362822201344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332148631834198727973682466049563863332540012906138755486311086168398522779355627836952027790758413284734734916053840969402100177101518150470302015201823568682445404144352100351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogK : Rat) * L2.lo))) = N3.frac (749869846637) 1099511627776 := root129_rdn_cert (749869846637 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749869846639 : Int)-1) * 160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000 < (109168524227494730904014529367115844802782745309285181930700141199141228449791234942343145470333322917047084380717699306095085307343941024701319256769826594864797631593290647389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51148204815893740864557382624976917136650275158190354418319334382383812621502390938484540114074890524041056449456292414330997907919828328807380185436432729968564110956234276863 rfl
  have hInt119 : (109168524227494730904014529367115844802782745309285181930700141199141228449791234942343145470333322917047084380717699306095085307343941024701319256769826594864797631593290647389 : Int) * 1099511627776 ≤ (749869846639 : Int) * 160070527323351364462816448455310531460356855049021207281865677363124948451502530339315503875082312598286415211376520012608477210394160035368189787607400448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108922322507457623598259065830333614323706579890830852863546342980741135830000139400830963761007422074245358761920227598277479302474331706560809602170967718031435889043765723136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) / q11EdgeS000G010082P06LogDown)) + ((q11EdgeS000G010082P06LogK : Rat) * L2.hi))) = N3.frac (749869846639) 1099511627776 := root129_rup_cert (749869846639 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P06LogPositive.lo = N3.frac (749869846637) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082P06LogPositive.hi = N3.frac (749869846639) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749869846637 : Int) * 1099511627776 = (749869846637 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogK : Rat) * L2.lo))) = q11EdgeS000G010082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749869846639 : Int) * 1099511627776 = (749869846639 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P06LogY * q11EdgeS000G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P06LogY) * q11EdgeS000G010082P06LogP6) / ((1 : Rat) - (q11EdgeS000G010082P06LogY ^ 2))))) + ((q11EdgeS000G010082P06LogUp - q11EdgeS000G010082P06LogDown) / q11EdgeS000G010082P06LogDown)) + ((q11EdgeS000G010082P06LogK : Rat) * L2.hi))) = q11EdgeS000G010082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P06LogValue : QI := ⟨((749869846637 : Rat) / 1099511627776), ((749869846639 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P06LogValue_exact : logI q11EdgeS000G010082P06LogArgument = q11EdgeS000G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P06LogArgument q11EdgeS000G010082P06LogK q11EdgeS000G010082P06LogPositive q11EdgeS000G010082P06LogValue q11EdgeS000G010082P06LogK_exact q11EdgeS000G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06LogArgument = N3.frac (49452281438527186614799788376443483038370241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (49452281438527186614799788376443483038370241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49452281438527186614799788376443483038370240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P06LogPositive.lo = N3.frac (749869846637) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082P06LogPositive.hi = N3.frac (749869846639) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082P06LogValue.lo = N3.frac (749869846637) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082P06LogValue.hi = N3.frac (749869846639) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749869846637 : Int) * 1099511627776 = (749869846637 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082P06LogPositive.lo = q11EdgeS000G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749869846639 : Int) * 1099511627776 = (749869846639 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082P06LogPositive.hi = q11EdgeS000G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P06AtanMagnitude : Rat := ((7031626989921080541921 : Rat) / 92213410850000000000)
def q11EdgeS000G010082P06AtanReduced : Rat := ((92213410850000000000 : Rat) / 7031626989921080541921)
def q11EdgeS000G010082P06AtanRatio : Rat := ((92213410850000000000 : Rat) / 7031626989921080541921)
def q11EdgeS000G010082P06AtanDown : Rat := ((14419097829 : Rat) / 1099511627776)
def q11EdgeS000G010082P06AtanUp : Rat := ((7209548915 : Rat) / 549755813888)
def q11EdgeS000G010082P06AtanIndex : Nat := 0
theorem q11EdgeS000G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P06AtanArgument = q11EdgeS000G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P06AtanArgument = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (7031626989921080541921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031626989921080541921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P06AtanMagnitude = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031626989921080541921 : Int) * 92213410850000000000 = (7031626989921080541921 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P06AtanArgument = q11EdgeS000G010082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P06AtanMagnitude = q11EdgeS000G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P06AtanMagnitude = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (7031626989921080541921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6939413579071080541920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (7031626989921080541921 : Int) = (92213410850000000000 : Int) * 1 * (7031626989921080541921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P06AtanMagnitude) = N3.frac (92213410850000000000) (7031626989921080541921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P06AtanReduced = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hInt14 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 7031626989921080541921 = (92213410850000000000 : Int) * 7031626989921080541921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P06AtanMagnitude) = q11EdgeS000G010082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P06AtanIndex_exact : atIdx q11EdgeS000G010082P06AtanReduced = q11EdgeS000G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P06AtanReduced = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031626989921080541921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031626989921080541920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 7031626989921080541921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6293919703121080541920 rfl
  have hBridge13 : q11EdgeS000G010082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P06AtanIndex]
theorem q11EdgeS000G010082P06AtanRatio_exact : (q11EdgeS000G010082P06AtanReduced - (q11EdgeS000G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P06AtanReduced * ((q11EdgeS000G010082P06AtanIndex : Rat) / 4)) = q11EdgeS000G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P06AtanReduced = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 7031626989921080541921) * (7031626989921080541921 : Int) = (92213410850000000000 : Int) * 7031626989921080541921 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P06AtanReduced - ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (7031626989921080541921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031626989921080541921 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P06AtanReduced * ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P06AtanReduced * ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (7031626989921080541921 : Int) = (92213410850000000000 : Int) * 7031626989921080541921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P06AtanReduced - ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P06AtanReduced * ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (7031626989921080541921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P06AtanRatio = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hInt35 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031626989921080541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 7031626989921080541921 = (92213410850000000000 : Int) * 7031626989921080541921 := rfl
  have hBridge38 : ((q11EdgeS000G010082P06AtanReduced - ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P06AtanReduced * ((q11EdgeS000G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P06AtanDown_exact : rdn q11EdgeS000G010082P06AtanRatio = q11EdgeS000G010082P06AtanDown := by
  have hBridge1 : q11EdgeS000G010082P06AtanRatio = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hInt2 : 0 < (7031626989921080541921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14419097829 : Int) * 7031626989921080541921 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751702446252765410491 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((14419097829 : Int)+1) * 7031626989921080541921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5279924543668315131429 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P06AtanRatio) = N3.frac (14419097829) 1099511627776 := root129_rdn_cert (14419097829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14419097829 : Int) * 1099511627776 = (14419097829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P06AtanRatio) = q11EdgeS000G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P06AtanUp_exact : rup q11EdgeS000G010082P06AtanRatio = q11EdgeS000G010082P06AtanUp := by
  have hBridge1 : q11EdgeS000G010082P06AtanRatio = N3.frac (92213410850000000000) (7031626989921080541921) := rfl
  have hInt2 : 0 < (7031626989921080541921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14419097830 : Int)-1) * 7031626989921080541921 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751702446252765410490 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (14419097830 : Int) * 7031626989921080541921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5279924543668315131430 rfl
  have hBridge5 : (rup q11EdgeS000G010082P06AtanRatio) = N3.frac (14419097830) 1099511627776 := root129_rup_cert (14419097830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P06AtanUp = N3.frac (7209548915) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14419097830 : Int) * 549755813888 = (7209548915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P06AtanRatio) = q11EdgeS000G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P06AtanH0 : Rat := ((994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G010082P06AtanH1 : Rat := ((822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G010082P06AtanH2 : Rat := ((136030513848077776213551573969143202694075123196436364396187240564475017477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G010082P06AtanH3 : Rat := ((16074367889488222289445391642583825432326919720855 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G010082P06AtanH4 : Rat := ((13296312822321100469148767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P06AtanP1 : Rat := ((207910382202272513241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P06AtanP2 : Rat := ((43226727027495035032986905736830520324081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P06AtanP3 : Rat := ((8987285337639795951845772217514027712271114792567593683656521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P06AtanP4 : Rat := ((1868549929509569747208698889186590751273849666622179168651273999665943609268494561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P06AtanP5 : Rat := ((388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P06AtanP6 : Rat := ((80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P06AtanH6_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 6 0 = q11EdgeS000G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P06AtanH5_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 5 1 = q11EdgeS000G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-207910382202272513241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH6)) = q11EdgeS000G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 5 0 q11EdgeS000G010082P06AtanH6 q11EdgeS000G010082P06AtanH5 q11EdgeS000G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c08fb93fb588f412 : q11EdgeS000G010082P06AtanH4 = N3.frac (13296312822321100469148767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanH4_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 4 2 = q11EdgeS000G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH4 = N3.frac (13296312822321100469148767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c08fb93fb588f412
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207910382202272513241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-207910382202272513241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH5) = N3.frac (-207910382202272513241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-207910382202272513241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296312822321100469148767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH5)) = N3.frac (13296312822321100469148767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296312822321100469148767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296312822321100469148767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH5)) = q11EdgeS000G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 4 1 q11EdgeS000G010082P06AtanH5 q11EdgeS000G010082P06AtanH4 q11EdgeS000G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d65ea7259203a8a : q11EdgeS000G010082P06AtanH3 = N3.frac (16074367889488222289445391642583825432326919720855) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanH3_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 3 3 = q11EdgeS000G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH3 = N3.frac (16074367889488222289445391642583825432326919720855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d65ea7259203a8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH4 = N3.frac (13296312822321100469148767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c08fb93fb588f412
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-207910382202272513241 : Int) * (13296312822321100469148767 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-307160164529972970734502470755397698334035983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH4) = N3.frac (-307160164529972970734502470755397698334035983) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-307160164529972970734502470755397698334035983 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074367889488222289445391642583825432326919720855 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH4)) = N3.frac (16074367889488222289445391642583825432326919720855) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074367889488222289445391642583825432326919720855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074367889488222289445391642583825432326919720855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH4)) = q11EdgeS000G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 3 2 q11EdgeS000G010082P06AtanH4 q11EdgeS000G010082P06AtanH3 q11EdgeS000G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3f8ebd79f92e5c81 : q11EdgeS000G010082P06AtanH2 = N3.frac (136030513848077776213551573969143202694075123196436364396187240564475017477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanH2_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 2 4 = q11EdgeS000G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH2 = N3.frac (136030513848077776213551573969143202694075123196436364396187240564475017477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f8ebd79f92e5c81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH3 = N3.frac (16074367889488222289445391642583825432326919720855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d65ea7259203a8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-207910382202272513241 : Int) * (16074367889488222289445391642583825432326919720855 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3342027971563432872466717612304604928227372597259075835287387011341055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH3) = N3.frac (-3342027971563432872466717612304604928227372597259075835287387011341055) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3342027971563432872466717612304604928227372597259075835287387011341055 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136030513848077776213551573969143202694075123196436364396187240564475017477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH3)) = N3.frac (136030513848077776213551573969143202694075123196436364396187240564475017477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136030513848077776213551573969143202694075123196436364396187240564475017477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136030513848077776213551573969143202694075123196436364396187240564475017477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH3)) = q11EdgeS000G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 2 3 q11EdgeS000G010082P06AtanH3 q11EdgeS000G010082P06AtanH2 q11EdgeS000G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e66d6074e509690d : q11EdgeS000G010082P06AtanH1 = N3.frac (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanH1_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 1 5 = q11EdgeS000G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH1 = N3.frac (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e66d6074e509690d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH2 = N3.frac (136030513848077776213551573969143202694075123196436364396187240564475017477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f8ebd79f92e5c81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-207910382202272513241 : Int) * (136030513848077776213551573969143202694075123196436364396187240564475017477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-28282156125325374331785367172179265074138497392830602789302369290627581100092771500830188912957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH2) = N3.frac (-28282156125325374331785367172179265074138497392830602789302369290627581100092771500830188912957) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-28282156125325374331785367172179265074138497392830602789302369290627581100092771500830188912957 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH2)) = N3.frac (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH2)) = q11EdgeS000G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 1 4 q11EdgeS000G010082P06AtanH2 q11EdgeS000G010082P06AtanH1 q11EdgeS000G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fff48978911597a : q11EdgeS000G010082P06AtanH0 = N3.frac (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanH0_exact : hsum (-q11EdgeS000G010082P06AtanDown ^ 2) 0 6 = q11EdgeS000G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge8 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (-207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P06AtanH0 = N3.frac (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fff48978911597a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P06AtanH1 = N3.frac (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e66d6074e509690d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-207910382202272513241 : Int) * (822270162361174405599088000773761026326818825615132824621243111903682711682246333444337912903842889 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-56986167910012148313536398291113594244785251440498287015128894982979182651689801273307209358388081981431487841678731083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH1) = N3.frac (-56986167910012148313536398291113594244785251440498287015128894982979182651689801273307209358388081981431487841678731083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-56986167910012148313536398291113594244785251440498287015128894982979182651689801273307209358388081981431487841678731083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH1)) = N3.frac (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P06AtanDown ^ 2)) * q11EdgeS000G010082P06AtanH1)) = q11EdgeS000G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P06AtanDown ^ 2) 0 5 q11EdgeS000G010082P06AtanH1 q11EdgeS000G010082P06AtanH0 q11EdgeS000G010082P06AtanH1_exact hBridge33
theorem q11EdgeS000G010082P06AtanP0_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_904d5e87d0ed1064 : q11EdgeS000G010082P06AtanP1 = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP1_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP1 = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_904d5e87d0ed1064
  have hBridge2 : q11EdgeS000G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP0 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207910382202272513241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (207910382202272513241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP0 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 0 q11EdgeS000G010082P06AtanP0 q11EdgeS000G010082P06AtanP1 q11EdgeS000G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9cd7219e0148631 : q11EdgeS000G010082P06AtanP2 = N3.frac (43226727027495035032986905736830520324081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP2_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP2 = N3.frac (43226727027495035032986905736830520324081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9cd7219e0148631
  have hBridge2 : q11EdgeS000G010082P06AtanP1 = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_904d5e87d0ed1064
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207910382202272513241 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43226727027495035032986905736830520324081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP1 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (43226727027495035032986905736830520324081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43226727027495035032986905736830520324081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43226727027495035032986905736830520324081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP1 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 1 q11EdgeS000G010082P06AtanP1 q11EdgeS000G010082P06AtanP2 q11EdgeS000G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a610ba16c3d933b : q11EdgeS000G010082P06AtanP3 = N3.frac (8987285337639795951845772217514027712271114792567593683656521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP3_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP3 = N3.frac (8987285337639795951845772217514027712271114792567593683656521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a610ba16c3d933b
  have hBridge2 : q11EdgeS000G010082P06AtanP2 = N3.frac (43226727027495035032986905736830520324081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9cd7219e0148631
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43226727027495035032986905736830520324081 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8987285337639795951845772217514027712271114792567593683656521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP2 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (8987285337639795951845772217514027712271114792567593683656521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8987285337639795951845772217514027712271114792567593683656521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8987285337639795951845772217514027712271114792567593683656521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP2 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 2 q11EdgeS000G010082P06AtanP2 q11EdgeS000G010082P06AtanP3 q11EdgeS000G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9a4619c3ee190ed0 : q11EdgeS000G010082P06AtanP4 = N3.frac (1868549929509569747208698889186590751273849666622179168651273999665943609268494561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP4_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP4 = N3.frac (1868549929509569747208698889186590751273849666622179168651273999665943609268494561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a4619c3ee190ed0
  have hBridge2 : q11EdgeS000G010082P06AtanP3 = N3.frac (8987285337639795951845772217514027712271114792567593683656521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a610ba16c3d933b
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8987285337639795951845772217514027712271114792567593683656521 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1868549929509569747208698889186590751273849666622179168651273999665943609268494561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP3 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (1868549929509569747208698889186590751273849666622179168651273999665943609268494561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1868549929509569747208698889186590751273849666622179168651273999665943609268494561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1868549929509569747208698889186590751273849666622179168651273999665943609268494561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP3 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 3 q11EdgeS000G010082P06AtanP3 q11EdgeS000G010082P06AtanP4 q11EdgeS000G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4a50120c5c70acb : q11EdgeS000G010082P06AtanP5 = N3.frac (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP5_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP5 = N3.frac (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4a50120c5c70acb
  have hBridge2 : q11EdgeS000G010082P06AtanP4 = N3.frac (1868549929509569747208698889186590751273849666622179168651273999665943609268494561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a4619c3ee190ed0
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1868549929509569747208698889186590751273849666622179168651273999665943609268494561 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP4 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP4 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 4 q11EdgeS000G010082P06AtanP4 q11EdgeS000G010082P06AtanP5 q11EdgeS000G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8003c8a68abbee1 : q11EdgeS000G010082P06AtanP6 = N3.frac (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanP6_exact : (q11EdgeS000G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P06AtanP6 = N3.frac (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f8003c8a68abbee1
  have hBridge2 : q11EdgeS000G010082P06AtanP5 = N3.frac (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4a50120c5c70acb
  have hBridge3 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14419097829 : Int) * (14419097829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (207910382202272513241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P06AtanDown ^ 2) = (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanDown) := pow_two q11EdgeS000G010082P06AtanDown
  have hBridge10 : (q11EdgeS000G010082P06AtanDown ^ 2) = N3.frac (207910382202272513241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388490930008364009155998083102244321228389740254677814935606973692503400402420053024953198414008982201 : Int) * (207910382202272513241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P06AtanP5 * (q11EdgeS000G010082P06AtanDown ^ 2)) = N3.frac (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P06AtanP5 * (q11EdgeS000G010082P06AtanDown ^ 2)) = q11EdgeS000G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P06AtanDown ^ 2) 5 q11EdgeS000G010082P06AtanP5 q11EdgeS000G010082P06AtanP6 q11EdgeS000G010082P06AtanP5_exact hBridge19
def q11EdgeS000G010082P06AtanSeries : QI := ⟨((225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Rat) / (5005 * 2 ^ 520)), ((225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082P06AtanShifted : QI := ⟨((225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Rat) / (5005 * 2 ^ 520)), ((225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082P06AtanPositive : QI := ⟨((510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G010082P06AtanValue : QI := ⟨((1712690554859 : Rat) / 1099511627776), ((1712690554861 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5ff1c67f092182cf : q11EdgeS000G010082P06AtanSeries.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32e597fec62f24e1 : q11EdgeS000G010082P06AtanSeries.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanSeries_exact : atser q11EdgeS000G010082P06AtanRatio = q11EdgeS000G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P06AtanRatio q11EdgeS000G010082P06AtanDown q11EdgeS000G010082P06AtanUp q11EdgeS000G010082P06AtanH0 q11EdgeS000G010082P06AtanP6 q11EdgeS000G010082P06AtanSeries
    q11EdgeS000G010082P06AtanDown_exact q11EdgeS000G010082P06AtanUp_exact q11EdgeS000G010082P06AtanH0_exact q11EdgeS000G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06AtanDown = N3.frac (14419097829) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P06AtanUp = N3.frac (7209548915) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P06AtanH0 = N3.frac (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fff48978911597a
  have hBridge7 : q11EdgeS000G010082P06AtanP6 = N3.frac (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f8003c8a68abbee1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14419097829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14419097829 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14419097829 : Int) * (994109216895549794869215344822868458022691944987810554152788723373166355293832170131140153803494677020841289721666106218677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (14334158051127512166960098317468908972627575056709526592847762815485704550473138101428281637002696190044268828379235766440608929952233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) = N3.frac (14334158051127512166960098317468908972627575056709526592847762815485704550473138101428281637002696190044268828379235766440608929952233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14419097829 : Int) * (80771297740155261122800272331809829382794552963717362910960220336023841662554939669214309918312169570444042834144705823441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) = N3.frac (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat)) = N3.frac (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14334158051127512166960098317468908972627575056709526592847762815485704550473138101428281637002696190044268828379235766440608929952233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) - ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat))) = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14334158051127512166960098317468908972627575056709526592847762815485704550473138101428281637002696190044268828379235766440608929952233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1164649243890585331778697509180207878494313348592162543319031633352523025808785681177594034278868171597469560595798934810621780409589 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (225276139015784522288312651754891539677284807510490592119697305065233122754114938703678744544803076491493260497136527359821968563663035800421520728910828874869 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) + ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat))) = N3.frac (225276139015784522288312651754891539677284807510490592119697305065233122754114938703678744544803076491493260497136527359821968563663035800421520728910828874869) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7209548915 : Int) * 1099511627776 - (14419097829 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P06AtanUp - q11EdgeS000G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((225276139015784522288312651754891539677284807510490592119697305065233122754114938703678744544803076491493260497136527359821968563663035800421520728910828874869 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) + ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P06AtanUp - q11EdgeS000G010082P06AtanDown)) = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P06AtanSeries.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ff1c67f092182cf
  have hBridge52 : q11EdgeS000G010082P06AtanSeries.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32e597fec62f24e1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) - ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat))) = q11EdgeS000G010082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanH0) + ((q11EdgeS000G010082P06AtanDown * q11EdgeS000G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P06AtanUp - q11EdgeS000G010082P06AtanDown)) = q11EdgeS000G010082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12fb560ff9cf1d2d : q11EdgeS000G010082P06AtanShifted.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fa28fe72ed5b97e : q11EdgeS000G010082P06AtanShifted.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanShifted_exact : atanS q11EdgeS000G010082P06AtanReduced = q11EdgeS000G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P06AtanReduced q11EdgeS000G010082P06AtanRatio q11EdgeS000G010082P06AtanIndex q11EdgeS000G010082P06AtanSeries q11EdgeS000G010082P06AtanShifted
    q11EdgeS000G010082P06AtanIndex_exact q11EdgeS000G010082P06AtanRatio_exact q11EdgeS000G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06AtanSeries.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ff1c67f092182cf
  have hBridge5 : q11EdgeS000G010082P06AtanSeries.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32e597fec62f24e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P06AtanSeries.lo) = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P06AtanSeries.hi) = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P06AtanShifted.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12fb560ff9cf1d2d
  have hBridge17 : q11EdgeS000G010082P06AtanShifted.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa28fe72ed5b97e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P06AtanSeries.lo) = q11EdgeS000G010082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P06AtanSeries.hi) = q11EdgeS000G010082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3724635f573bed50 : q11EdgeS000G010082P06AtanPositive.lo = N3.frac (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf75f4d74a38e18a : q11EdgeS000G010082P06AtanPositive.hi = N3.frac (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P06AtanPositive_exact : atanP q11EdgeS000G010082P06AtanMagnitude = q11EdgeS000G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P06AtanMagnitude q11EdgeS000G010082P06AtanReduced q11EdgeS000G010082P06AtanShifted q11EdgeS000G010082P06AtanPositive
    q11EdgeS000G010082P06AtanReduced_exact q11EdgeS000G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06AtanMagnitude = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (7031626989921080541921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6939413579071080541920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P06AtanShifted.lo = N3.frac (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12fb560ff9cf1d2d
  have hBridge24 : q11EdgeS000G010082P06AtanShifted.hi = N3.frac (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa28fe72ed5b97e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (225276139031408873782644192872956433812399604870762325823735485675283203337039924256471671473505208537326037812791461150084608711254752918696358596868811205749 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P06AtanShifted.hi) = N3.frac (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (225276139015784522288311754974973743926579337913408523359630864443954706788956583049321063102073203726518753749730132631329838512101377035241716550139913491339 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P06AtanShifted.lo) = N3.frac (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P06AtanPositive.lo = N3.frac (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3724635f573bed50
  have hBridge46 : q11EdgeS000G010082P06AtanPositive.hi = N3.frac (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf75f4d74a38e18a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P06AtanShifted.hi) = q11EdgeS000G010082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P06AtanShifted.lo) = q11EdgeS000G010082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P06AtanValue_exact : atanI q11EdgeS000G010082P06AtanArgument = q11EdgeS000G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P06AtanArgument q11EdgeS000G010082P06AtanMagnitude q11EdgeS000G010082P06AtanPositive q11EdgeS000G010082P06AtanValue
    q11EdgeS000G010082P06AtanMagnitude_exact q11EdgeS000G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06AtanArgument = N3.frac (7031626989921080541921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (7031626989921080541921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031626989921080541921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P06AtanPositive.lo = N3.frac (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3724635f573bed50
  have hBridge10 : q11EdgeS000G010082P06AtanPositive.hi = N3.frac (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf75f4d74a38e18a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1712690554859 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211262122605678927327748883409449677675920387842796649537163959044235223987494350299754654216528371827432235992845472833073794891809672184275008107530582008901416527748661248 rfl
  have hInt13 : (510400375941253790165349235075779538937506724419441175018360928511414238019795773575144811966985117420385153144539991829961657248386272092326959441906954735332589535036187423 : Int) * 1099511627776 < ((1712690554859 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116404277244724873860571405242992997460965480966114135890113506902187769032613572644060682025294634303371521088323290274948852488433455660363177504165955591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P06AtanPositive.lo) = N3.frac (1712690554859) 1099511627776 := root129_rdn_cert (1712690554859 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1712690554861 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211262124407062817500826367028624065917986070777331936523204104919415514033749321130456778780390430286798290372141080669661919326285828844072753087016657087319828135344603135 rfl
  have hInt17 : (510400375941551801021600536242702431392503430441815513837772939284584167628772739770064583494345941550691221785570070310451544300835294006230083887280019772489931158895451361 : Int) * 1099511627776 ≤ (1712690554861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116404275443340983687493921623818609218899798031578848904073361027007478986358601813358557461432575844005466709027682438360728053957299000565432524679880512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G010082P06AtanPositive.hi) = N3.frac (1712690554861) 1099511627776 := root129_rup_cert (1712690554861 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P06AtanValue.lo = N3.frac (1712690554859) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P06AtanValue.hi = N3.frac (1712690554861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712690554859 : Int) * 1099511627776 = (1712690554859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P06AtanPositive.lo) = q11EdgeS000G010082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712690554861 : Int) * 1099511627776 = (1712690554861 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P06AtanPositive.hi) = q11EdgeS000G010082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P06 : EV := ⟨⟨((-123417496975 : Rat) / 137438953472), ((-987339975797 : Rat) / 1099511627776)⟩, ⟨((749869846637 : Rat) / 2199023255552), ((749869846639 : Rat) / 2199023255552)⟩, ⟨((1712690554859 : Rat) / 1099511627776), ((1712690554861 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P06AtU_exact : edge q11EdgeS000G010082P06U q11EdgeS000G010082Y = q11EdgeS000G010082P06 := by
  refine q11Edge082_exact q11EdgeS000G010082P06U q11EdgeS000G010082Y q11EdgeS000G010082P06LogArgument q11EdgeS000G010082P06AtanArgument q11EdgeS000G010082P06LogValue q11EdgeS000G010082P06AtanValue q11EdgeS000G010082P06
    q11EdgeS000G010082P06LogArgument_exact q11EdgeS000G010082P06AtanArgument_exact q11EdgeS000G010082P06LogValue_exact q11EdgeS000G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P06U = N3.frac (7031626989921080541921) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (7031626989921080541921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031626989921080541921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P06LogValue.lo = N3.frac (749869846637) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082P06LogValue.hi = N3.frac (749869846639) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749869846637 : Int) * (2199023255552 : Int) = (749869846637 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) = N3.frac (749869846637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749869846639 : Int) * (2199023255552 : Int) = (749869846639 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) = N3.frac (749869846639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P06AtanValue.lo = N3.frac (1712690554859) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P06AtanValue.hi = N3.frac (1712690554861) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749869846637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449153408915 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449153408915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031626989921080541921 : Int) * (-1449153408915 : Int) * (2199165884284063845444493508608000 : Int) = (-2037981244532570842829018542525143 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2037981244532570842829018542525143) (2199165884284063845444493508608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1712690554859 : Int) * (8590491735484624396267552768 : Int) = (246770371553324110656484375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.lo) = N3.frac (246770371553324110656484375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199165884284063845444493508608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2037981244532570842829018542525143 : Int) * 8590491735484624396267552768 + (246770371553324110656484375 : Int) * 2199165884284063845444493508608000) * (2199165884284063845444493508608000 : Int) = (-1974808029414919870500958542525143 : Int) * 2199165884284063845444493508608000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.lo)) = N3.frac (-1974808029414919870500958542525143) (2199165884284063845444493508608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749869846639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449153408913 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449153408913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031626989921080541921 : Int) * (-1449153408913 : Int) * (10995829421420319227222467543040000 : Int) = (-10189906222648790960165250551541873 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189906222648790960165250551541873) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (660807056575740338174427136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1712690554861 : Int) * (660807056575740338174427136 : Int) = (18982336273354790581953125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.hi) = N3.frac (18982336273354790581953125) (660807056575740338174427136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (660807056575740338174427136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189906222648790960165250551541873 : Int) * 660807056575740338174427136 + (18982336273354790581953125 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-9874040147060167244881550551541873 : Int) * 10995829421420319227222467543040000 * 660807056575740338174427136 := rfl
  have hBridge77 : ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.hi)) = N3.frac (-9874040147060167244881550551541873) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199165884284063845444493508608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-987339975800 : Int) * 2199165884284063845444493508608000 ≤ (-1974808029414919870500958542525143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2099761771705109372167314349228032 rfl
  have hInt80 : (-1974808029414919870500958542525143 : Int) * 1099511627776 < ((-987339975800 : Int)+1) * 2199165884284063845444493508608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99404112578954473277179159379967 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.lo))) = N3.frac (-987339975800) 1099511627776 := root129_rdn_cert (-987339975800 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-987339975797 : Int)-1) * 10995829421420319227222467543040000 < (-9874040147060167244881550551541873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4375420160754315470318754492055551 rfl
  have hInt84 : (-9874040147060167244881550551541873 : Int) * 1099511627776 ≤ (-987339975797 : Int) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6620409260666003756903713050984448 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.hi))) = N3.frac (-987339975797) 1099511627776 := root129_rup_cert (-987339975797 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P06.g.lo = N3.frac (-123417496975) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-987339975800 : Int) * 137438953472 = (-123417496975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.lo))) = q11EdgeS000G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P06.g.hi = N3.frac (-987339975797) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-987339975797 : Int) * 1099511627776 = (-987339975797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P06AtanValue.hi))) = q11EdgeS000G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P06.l.lo = N3.frac (749869846637) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749869846637 : Int) * 2199023255552 = (749869846637 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.lo) = q11EdgeS000G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P06.l.hi = N3.frac (749869846639) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749869846639 : Int) * 2199023255552 = (749869846639 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P06LogValue.hi) = q11EdgeS000G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P06.a.lo = N3.frac (1712690554859) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712690554859 : Int) * 1099511627776 = (1712690554859 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P06AtanValue.lo = q11EdgeS000G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P06.a.hi = N3.frac (1712690554861) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712690554861 : Int) * 1099511627776 = (1712690554861 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P06AtanValue.hi = q11EdgeS000G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P06_exact : edge (q11EdgeS000G010082X - pinnedEdge 6) q11EdgeS000G010082Y = q11EdgeS000G010082P06 := by
  rw [q11EdgeS000G010082P06U_exact]
  exact q11EdgeS000G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
