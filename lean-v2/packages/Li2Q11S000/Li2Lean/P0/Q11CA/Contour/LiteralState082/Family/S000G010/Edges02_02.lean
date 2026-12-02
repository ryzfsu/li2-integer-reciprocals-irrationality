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
def q11EdgeS000G010082P02U : Rat := ((9531789140016246364421 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082P02LogArgument : Rat := ((90863507522872244337627904320236899934665241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082P02AtanArgument : Rat := ((9531789140016246364421 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082P02U_exact : q11EdgeS000G010082X - pinnedEdge 2 = q11EdgeS000G010082P02U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (16 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (9531789140016246364421 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 2) = N3.frac (9531789140016246364421) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P02U = N3.frac (9531789140016246364421) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531789140016246364421 : Int) * 5000324300190331645000 = (9531789140016246364421 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 2) = q11EdgeS000G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P02LogArgument_exact : q11EdgeS000G010082P02U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P02LogArgument := by
  have hBridge1 : q11EdgeS000G010082P02U = N3.frac (9531789140016246364421) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531789140016246364421 : Int) * (9531789140016246364421 : Int) * (25003243107073929899141173135088406025000000 : Int) = (90855004209731653439905404320236899934665241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082P02U * q11EdgeS000G010082P02U) = N3.frac (90855004209731653439905404320236899934665241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02U ^ 2) = (q11EdgeS000G010082P02U * q11EdgeS000G010082P02U) := pow_two q11EdgeS000G010082P02U
  have hBridge8 : (q11EdgeS000G010082P02U ^ 2) = N3.frac (90855004209731653439905404320236899934665241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90855004209731653439905404320236899934665241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P02U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P02LogArgument = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 = (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P02U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P02AtanArgument_exact : q11EdgeS000G010082P02U / q11EdgeS000G010082Y = q11EdgeS000G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P02U = N3.frac (9531789140016246364421) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531789140016246364421 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (9531789140016246364421 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P02U / q11EdgeS000G010082Y) = N3.frac (9531789140016246364421) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P02AtanArgument = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531789140016246364421 : Int) * 92213410850000000000 = (9531789140016246364421 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P02U / q11EdgeS000G010082Y) = q11EdgeS000G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P02LogK : Int := 2
def q11EdgeS000G010082P02LogDown : Rat := ((998925245757 : Rat) / 1099511627776)
def q11EdgeS000G010082P02LogUp : Rat := ((499462622879 : Rat) / 549755813888)
def q11EdgeS000G010082P02LogY : Rat := ((-100586382019 : Rat) / 2098436873533)
theorem q11EdgeS000G010082P02LogK_exact : logRed q11EdgeS000G010082P02LogArgument = q11EdgeS000G010082P02LogK := by
  have hBridge1 : q11EdgeS000G010082P02LogArgument = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5968489071797397123690889828888033735128361 : Int) * 90863507522872244337627904320236899934665241 + (-21689900360246096944833523259479384150602028 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P02LogArgument.num = (90863507522872244337627904320236899934665241 : Int) ∧ q11EdgeS000G010082P02LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (5968489071797397123690889828888033735128361) (-21689900360246096944833523259479384150602028) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90863507522872244337627904320236899934665241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90863507522872244337627904320236899934665241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90863507522872244337627904320236899934665241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90863507522872244337627904320236899934665241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P02LogArgument / pow2z (2 : Int)) = N3.frac (90863507522872244337627904320236899934665241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100012972428295719596564692540353624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100012972428295719596564692540353624099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90863507522872244337627904320236899934665241 : Int) * 3 ≤ (4 : Int) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127461367144566145373375057200703796596004277 rfl
  have hBridge42 : (q11EdgeS000G010082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100012972428295719596564692540353624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100012972428295719596564692540353624099999999 rfl
  have hInt45 : (2 : Int) * 100012972428295719596564692540353624100000000 ≤ (90863507522872244337627904320236899934665241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72564577712025293819754327880003451603995723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90863507522872244337627904320236899934665241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G010082P02LogDown_exact : rdn (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK) = q11EdgeS000G010082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogArgument = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90863507522872244337627904320236899934665241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK) = N3.frac (90863507522872244337627904320236899934665241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998925245757 : Int) * 100012972428295719596564692540353624100000000 ≤ (90863507522872244337627904320236899934665241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86716163886109616921368031325709237857334016 rfl
  have hInt18 : (90863507522872244337627904320236899934665241 : Int) * 1099511627776 < ((998925245757 : Int)+1) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13296808542186102675196661214644386242665983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK)) = N3.frac (998925245757) 1099511627776 := root129_rdn_cert (998925245757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P02LogDown = N3.frac (998925245757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998925245757 : Int) * 1099511627776 = (998925245757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK)) = q11EdgeS000G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P02LogUp_exact : rup (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK) = q11EdgeS000G010082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogArgument = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90863507522872244337627904320236899934665241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (90863507522872244337627904320236899934665241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK) = N3.frac (90863507522872244337627904320236899934665241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998925245758 : Int)-1) * 100012972428295719596564692540353624100000000 < (90863507522872244337627904320236899934665241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86716163886109616921368031325709237857334015 rfl
  have hInt18 : (90863507522872244337627904320236899934665241 : Int) * 1099511627776 ≤ (998925245758 : Int) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13296808542186102675196661214644386242665984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK)) = N3.frac (998925245758) 1099511627776 := root129_rup_cert (998925245758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P02LogUp = N3.frac (499462622879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998925245758 : Int) * 549755813888 = (499462622879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P02LogArgument / pow2z q11EdgeS000G010082P02LogK)) = q11EdgeS000G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P02LogY_exact : logCoordinate q11EdgeS000G010082P02LogDown = q11EdgeS000G010082P02LogY := by
  have hBridge1 : q11EdgeS000G010082P02LogDown = N3.frac (998925245757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998925245757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100586382019 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P02LogDown - (1 : Rat)) = N3.frac (-100586382019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998925245757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098436873533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P02LogDown + (1 : Rat)) = N3.frac (2098436873533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100586382019 : Int) * 1099511627776 * (2098436873533 : Int) = (-100586382019 : Int) * 1099511627776 * (2098436873533 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P02LogDown - (1 : Rat)) / (q11EdgeS000G010082P02LogDown + (1 : Rat))) = N3.frac (-100586382019) (2098436873533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P02LogDown = ((q11EdgeS000G010082P02LogDown - (1 : Rat)) / (q11EdgeS000G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P02LogDown = N3.frac (-100586382019) (2098436873533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt23 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100586382019 : Int) * 2098436873533 = (-100586382019 : Int) * 2098436873533 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P02LogDown = q11EdgeS000G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P02LogH0 : Rat := ((820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796 : Rat) / 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255)
def q11EdgeS000G010082P02LogH1 : Rat := ((62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381 : Rat) / 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295)
def q11EdgeS000G010082P02LogH2 : Rat := ((8466893513922796711657798758901872878820465981936396883940009768978795959456 : Rat) / 42264978570975632487731335080935884278688918119876227318569662206919925829655)
def q11EdgeS000G010082P02LogH3 : Rat := ((274724676108845371335947666648517549457701553332905 : Rat) / 1919635756087614515036609411828170881696459061828179)
def q11EdgeS000G010082P02LogH4 : Rat := ((48528869016461520053570228 : Rat) / 435940293908092231754306811)
def q11EdgeS000G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P02LogP1 : Rat := ((10117620247672206516361 : Rat) / 4403437312202951835902089)
def q11EdgeS000G010082P02LogP2 : Rat := ((102366239476106601529650642322972191360682321 : Rat) / 19390260162501156717541509210385564461580394563921)
def q11EdgeS000G010082P02LogP3 : Rat := ((1035702737201518077597964005913179768654089096082595810463409953881 : Rat) / 85383795092880065631780474910981584401391753777527731956706388296807930969)
def q11EdgeS000G010082P02LogP4 : Rat := ((10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041 : Rat) / 375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241)
def q11EdgeS000G010082P02LogP5 : Rat := ((106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801 : Rat) / 1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449)
def q11EdgeS000G010082P02LogP6 : Rat := ((1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161 : Rat) / 7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961)
theorem q11EdgeS000G010082P02LogH6_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 6 0 = q11EdgeS000G010082P02LogH6 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P02LogH5_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 5 1 = q11EdgeS000G010082P02LogH5 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403437312202951835902089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH6)) = q11EdgeS000G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 5 0 q11EdgeS000G010082P02LogH6 q11EdgeS000G010082P02LogH5 q11EdgeS000G010082P02LogH6_exact hBridge32
theorem q11EdgeS000G010082P02LogH4_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 4 2 = q11EdgeS000G010082P02LogH4 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH4 = N3.frac (48528869016461520053570228) (435940293908092231754306811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48437810434232470194922979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (1 : Int) * (48437810434232470194922979 : Int) = (10117620247672206516361 : Int) * 4403437312202951835902089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH5) = N3.frac (10117620247672206516361) (48437810434232470194922979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48437810434232470194922979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435940293908092231754306811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48437810434232470194922979 + (10117620247672206516361 : Int) * 9) * (435940293908092231754306811 : Int) = (48528869016461520053570228 : Int) * 9 * 48437810434232470194922979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH5)) = N3.frac (48528869016461520053570228) (435940293908092231754306811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435940293908092231754306811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435940293908092231754306811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48528869016461520053570228 : Int) * 435940293908092231754306811 = (48528869016461520053570228 : Int) * 435940293908092231754306811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH5)) = q11EdgeS000G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 4 1 q11EdgeS000G010082P02LogH5 q11EdgeS000G010082P02LogH4 q11EdgeS000G010082P02LogH5_exact hBridge32
theorem q11EdgeS000G010082P02LogH3_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 3 3 = q11EdgeS000G010082P02LogH3 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH3 = N3.frac (274724676108845371335947666648517549457701553332905) (1919635756087614515036609411828170881696459061828179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH4 = N3.frac (48528869016461520053570228) (435940293908092231754306811) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435940293908092231754306811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (48528869016461520053570228 : Int) * (1919635756087614515036609411828170881696459061828179 : Int) = (490996667757583473574893530207423501064544500308 : Int) * 4403437312202951835902089 * 435940293908092231754306811 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH4) = N3.frac (490996667757583473574893530207423501064544500308) (1919635756087614515036609411828170881696459061828179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919635756087614515036609411828170881696459061828179 + (490996667757583473574893530207423501064544500308 : Int) * 7) * (1919635756087614515036609411828170881696459061828179 : Int) = (274724676108845371335947666648517549457701553332905 : Int) * 7 * 1919635756087614515036609411828170881696459061828179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH4)) = N3.frac (274724676108845371335947666648517549457701553332905) (1919635756087614515036609411828170881696459061828179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274724676108845371335947666648517549457701553332905 : Int) * 1919635756087614515036609411828170881696459061828179 = (274724676108845371335947666648517549457701553332905 : Int) * 1919635756087614515036609411828170881696459061828179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH4)) = q11EdgeS000G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 3 2 q11EdgeS000G010082P02LogH4 q11EdgeS000G010082P02LogH3 q11EdgeS000G010082P02LogH4_exact hBridge32
theorem q11EdgeS000G010082P02LogH2_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 2 4 = q11EdgeS000G010082P02LogH2 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH2 = N3.frac (8466893513922796711657798758901872878820465981936396883940009768978795959456) (42264978570975632487731335080935884278688918119876227318569662206919925829655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH3 = N3.frac (274724676108845371335947666648517549457701553332905) (1919635756087614515036609411828170881696459061828179) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1919635756087614515036609411828170881696459061828179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8452995714195126497546267016187176855737783623975245463713932441383985165931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (274724676108845371335947666648517549457701553332905 : Int) * (8452995714195126497546267016187176855737783623975245463713932441383985165931 : Int) = (2779559945534042822306348542939204616536471592230284045215465518962158705 : Int) * 4403437312202951835902089 * 1919635756087614515036609411828170881696459061828179 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH3) = N3.frac (2779559945534042822306348542939204616536471592230284045215465518962158705) (8452995714195126497546267016187176855737783623975245463713932441383985165931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8452995714195126497546267016187176855737783623975245463713932441383985165931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42264978570975632487731335080935884278688918119876227318569662206919925829655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8452995714195126497546267016187176855737783623975245463713932441383985165931 + (2779559945534042822306348542939204616536471592230284045215465518962158705 : Int) * 5) * (42264978570975632487731335080935884278688918119876227318569662206919925829655 : Int) = (8466893513922796711657798758901872878820465981936396883940009768978795959456 : Int) * 5 * 8452995714195126497546267016187176855737783623975245463713932441383985165931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH3)) = N3.frac (8466893513922796711657798758901872878820465981936396883940009768978795959456) (42264978570975632487731335080935884278688918119876227318569662206919925829655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42264978570975632487731335080935884278688918119876227318569662206919925829655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42264978570975632487731335080935884278688918119876227318569662206919925829655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8466893513922796711657798758901872878820465981936396883940009768978795959456 : Int) * 42264978570975632487731335080935884278688918119876227318569662206919925829655 = (8466893513922796711657798758901872878820465981936396883940009768978795959456 : Int) * 42264978570975632487731335080935884278688918119876227318569662206919925829655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH3)) = q11EdgeS000G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 2 3 q11EdgeS000G010082P02LogH3 q11EdgeS000G010082P02LogH2 q11EdgeS000G010082P02LogH3_exact hBridge32
theorem q11EdgeS000G010082P02LogH1_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 1 5 = q11EdgeS000G010082P02LogH1 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH1 = N3.frac (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381) (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH2 = N3.frac (8466893513922796711657798758901872878820465981936396883940009768978795959456) (42264978570975632487731335080935884278688918119876227318569662206919925829655) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42264978570975632487731335080935884278688918119876227318569662206919925829655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (8466893513922796711657798758901872878820465981936396883940009768978795959456 : Int) * (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) = (85664813251349765398127554887562935625833141402524797115647324474423268107987361542014140356659616 : Int) * 4403437312202951835902089 * 42264978570975632487731335080935884278688918119876227318569662206919925829655 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH2) = N3.frac (85664813251349765398127554887562935625833141402524797115647324474423268107987361542014140356659616) (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 + (85664813251349765398127554887562935625833141402524797115647324474423268107987361542014140356659616 : Int) * 3) * (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) = (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381 : Int) * 3 * 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH2)) = N3.frac (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381) (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381 : Int) * 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 = (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381 : Int) * 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH2)) = q11EdgeS000G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 1 4 q11EdgeS000G010082P02LogH2 q11EdgeS000G010082P02LogH1 q11EdgeS000G010082P02LogH2_exact hBridge32
theorem q11EdgeS000G010082P02LogH0_exact : hsum (q11EdgeS000G010082P02LogY ^ 2) 0 6 = q11EdgeS000G010082P02LogH0 := by
  have hBridge1 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt2 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge6 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge8 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P02LogH0 = N3.frac (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796) (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P02LogH1 = N3.frac (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381) (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295) := rfl
  have hInt19 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10117620247672206516361 : Int) * (62122726026215448210270626799804609432090457159239126942467380257210868114901693942585537019914209381 : Int) * (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) = (628534150683430572845345122261352162296186163151619622676555216394767801940353726853807363639175286421621869278085556182541 : Int) * 4403437312202951835902089 * 186111183638892295334617497734751139489393872053509806436055198798209334540381119743130568638672649295 := rfl
  have hBridge23 : ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH1) = N3.frac (628534150683430572845345122261352162296186163151619622676555216394767801940353726853807363639175286421621869278085556182541) (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 + (628534150683430572845345122261352162296186163151619622676555216394767801940353726853807363639175286421621869278085556182541 : Int) * 1) * (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) = (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796 : Int) * 1 * 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH1)) = N3.frac (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796) (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796 : Int) * 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 = (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796 : Int) * 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P02LogY ^ 2) * q11EdgeS000G010082P02LogH1)) = q11EdgeS000G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 0 5 q11EdgeS000G010082P02LogH1 q11EdgeS000G010082P02LogH0 q11EdgeS000G010082P02LogH1_exact hBridge32
theorem q11EdgeS000G010082P02LogP0_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P02LogP0 := by
  have hBridge1 : q11EdgeS000G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P02LogP1_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P02LogP1 := by
  have hBridge1 : q11EdgeS000G010082P02LogP1 = N3.frac (10117620247672206516361) (4403437312202951835902089) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10117620247672206516361 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 1 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP0 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10117620247672206516361 : Int) * 4403437312202951835902089 = (10117620247672206516361 : Int) * 4403437312202951835902089 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP0 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 0 q11EdgeS000G010082P02LogP0 q11EdgeS000G010082P02LogP1 q11EdgeS000G010082P02LogP0_exact hBridge19
theorem q11EdgeS000G010082P02LogP2_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P02LogP2 := by
  have hBridge1 : q11EdgeS000G010082P02LogP2 = N3.frac (102366239476106601529650642322972191360682321) (19390260162501156717541509210385564461580394563921) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP1 = N3.frac (10117620247672206516361) (4403437312202951835902089) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19390260162501156717541509210385564461580394563921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10117620247672206516361 : Int) * (10117620247672206516361 : Int) * (19390260162501156717541509210385564461580394563921 : Int) = (102366239476106601529650642322972191360682321 : Int) * 4403437312202951835902089 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP1 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (102366239476106601529650642322972191360682321) (19390260162501156717541509210385564461580394563921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19390260162501156717541509210385564461580394563921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19390260162501156717541509210385564461580394563921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102366239476106601529650642322972191360682321 : Int) * 19390260162501156717541509210385564461580394563921 = (102366239476106601529650642322972191360682321 : Int) * 19390260162501156717541509210385564461580394563921 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP1 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 1 q11EdgeS000G010082P02LogP1 q11EdgeS000G010082P02LogP2 q11EdgeS000G010082P02LogP1_exact hBridge19
theorem q11EdgeS000G010082P02LogP3_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P02LogP3 := by
  have hBridge1 : q11EdgeS000G010082P02LogP3 = N3.frac (1035702737201518077597964005913179768654089096082595810463409953881) (85383795092880065631780474910981584401391753777527731956706388296807930969) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP2 = N3.frac (102366239476106601529650642322972191360682321) (19390260162501156717541509210385564461580394563921) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (19390260162501156717541509210385564461580394563921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85383795092880065631780474910981584401391753777527731956706388296807930969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102366239476106601529650642322972191360682321 : Int) * (10117620247672206516361 : Int) * (85383795092880065631780474910981584401391753777527731956706388296807930969 : Int) = (1035702737201518077597964005913179768654089096082595810463409953881 : Int) * 19390260162501156717541509210385564461580394563921 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP2 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (1035702737201518077597964005913179768654089096082595810463409953881) (85383795092880065631780474910981584401391753777527731956706388296807930969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85383795092880065631780474910981584401391753777527731956706388296807930969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85383795092880065631780474910981584401391753777527731956706388296807930969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1035702737201518077597964005913179768654089096082595810463409953881 : Int) * 85383795092880065631780474910981584401391753777527731956706388296807930969 = (1035702737201518077597964005913179768654089096082595810463409953881 : Int) * 85383795092880065631780474910981584401391753777527731956706388296807930969 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP2 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 2 q11EdgeS000G010082P02LogP2 q11EdgeS000G010082P02LogP3 q11EdgeS000G010082P02LogP2_exact hBridge19
theorem q11EdgeS000G010082P02LogP4_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P02LogP4 := by
  have hBridge1 : q11EdgeS000G010082P02LogP4 = N3.frac (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041) (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP3 = N3.frac (1035702737201518077597964005913179768654089096082595810463409953881) (85383795092880065631780474910981584401391753777527731956706388296807930969) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (85383795092880065631780474910981584401391753777527731956706388296807930969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035702737201518077597964005913179768654089096082595810463409953881 : Int) * (10117620247672206516361 : Int) * (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 : Int) = (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041 : Int) * 85383795092880065631780474910981584401391753777527731956706388296807930969 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP3 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041) (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041 : Int) * 375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 = (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041 : Int) * 375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP3 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 3 q11EdgeS000G010082P02LogP3 q11EdgeS000G010082P02LogP4 q11EdgeS000G010082P02LogP3_exact hBridge19
theorem q11EdgeS000G010082P02LogP5_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P02LogP5 := by
  have hBridge1 : q11EdgeS000G010082P02LogP5 = N3.frac (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801) (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP4 = N3.frac (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041) (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10478846984479605550001462497187308410606554754770508893177368143721364066762358681947041 : Int) * (10117620247672206516361 : Int) * (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 : Int) = (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801 : Int) * 375982189169479384514378783302527554524028024350524861486980199592342089980567918672991047754894241 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP4 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801) (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801 : Int) * 1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 = (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801 : Int) * 1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP4 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 4 q11EdgeS000G010082P02LogP4 q11EdgeS000G010082P02LogP5 q11EdgeS000G010082P02LogP4_exact hBridge19
theorem q11EdgeS000G010082P02LogP6_exact : (q11EdgeS000G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P02LogP6 := by
  have hBridge1 : q11EdgeS000G010082P02LogP6 = N3.frac (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161) (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961) := rfl
  have hBridge2 : q11EdgeS000G010082P02LogP5 = N3.frac (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801) (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449) := rfl
  have hBridge3 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hInt4 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge8 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge10 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge9.trans hBridge8
  have hInt11 : (1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106020994422429701098185373322371376630275736285376168570801384522190007528710455251912944360974311011302037801 : Int) * (10117620247672206516361 : Int) * (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 : Int) = (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161 : Int) * 1655614000512634088943842899023082663952726172538053560121790033400370430378354688414177963371169962701548429720047025969449 * 4403437312202951835902089 := rfl
  have hBridge15 : (q11EdgeS000G010082P02LogP5 * (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161) (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161 : Int) * 7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 = (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161 : Int) * 7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 := rfl
  have hBridge19 : (q11EdgeS000G010082P02LogP5 * (q11EdgeS000G010082P02LogY ^ 2)) = q11EdgeS000G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02LogY ^ 2) 5 q11EdgeS000G010082P02LogP5 q11EdgeS000G010082P02LogP6 q11EdgeS000G010082P02LogP5_exact hBridge19
def q11EdgeS000G010082P02LogPositive : QI := ⟨((1418758042163 : Rat) / 1099511627776), ((1418758042165 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P02LogPositive_exact : logPos q11EdgeS000G010082P02LogArgument q11EdgeS000G010082P02LogK = q11EdgeS000G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P02LogArgument q11EdgeS000G010082P02LogK q11EdgeS000G010082P02LogDown q11EdgeS000G010082P02LogUp q11EdgeS000G010082P02LogY q11EdgeS000G010082P02LogH0 q11EdgeS000G010082P02LogP6 q11EdgeS000G010082P02LogPositive
    q11EdgeS000G010082P02LogDown_exact q11EdgeS000G010082P02LogUp_exact q11EdgeS000G010082P02LogY_exact q11EdgeS000G010082P02LogH0_exact q11EdgeS000G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02LogDown = N3.frac (998925245757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P02LogUp = N3.frac (499462622879) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P02LogY = N3.frac (-100586382019) (2098436873533) := rfl
  have hBridge7 : q11EdgeS000G010082P02LogH0 = N3.frac (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796) (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255) := rfl
  have hBridge8 : q11EdgeS000G010082P02LogP6 = N3.frac (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161) (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998925245757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998925245756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098436873533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098436873532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100586382019 : Int) * 1 < (0 : Int) * 2098436873533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100586382018 rfl
  have hBridge16 : q11EdgeS000G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P02LogY) = N3.frac (100586382019) (2098436873533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100586382019) (2098436873533))
  have hInt18 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100586382019 : Int) * (820157464404437304600047580138687270818895641569488131882962621749578130839225924491871899232368306823688094580701363411059796 : Int) * (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) = (-82496672030319125039235051901406514823761947966602629967866332068800864020682343911187875316598071360275695159996630965019009570108208124 : Int) * 2098436873533 * 819528930253753874027202235016425918656599455406336512260286066533183363037285570765018091868729131537266472711423277854877255 := rfl
  have hBridge22 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0) = N3.frac (-82496672030319125039235051901406514823761947966602629967866332068800864020682343911187875316598071360275695159996630965019009570108208124) (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82496672030319125039235051901406514823761947966602629967866332068800864020682343911187875316598071360275695159996630965019009570108208124 : Int) * (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) = (-164993344060638250078470103802813029647523895933205259935732664137601728041364687822375750633196142720551390319993261930038019140216416248 : Int) * 1 * 1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) = N3.frac (-164993344060638250078470103802813029647523895933205259935732664137601728041364687822375750633196142720551390319993261930038019140216416248) (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15298428369956133585990899934943615117176922799405656297697737878826804646140151845150261313115120229917348176007739004006724760274916508219455816646676254639213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100586382019 : Int) * (1072680159846716818086988948702307984067375950345892032914482177880769935825260305320740709163504942744957504372476462575990546962161 : Int) * (15298428369956133585990899934943615117176922799405656297697737878826804646140151845150261313115120229917348176007739004006724760274916508219455816646676254639213 : Int) = (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 2098436873533 * 7290392464462929975607685701367638252679508463215742533706300874918597696509567230098258943180869379053245790430960940185033900305607830098669278961 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) = N3.frac (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059) (15298428369956133585990899934943615117176922799405656297697737878826804646140151845150261313115120229917348176007739004006724760274916508219455816646676254639213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098436873533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100586382019 : Int) * (-100586382019 : Int) * (4403437312202951835902089 : Int) = (10117620247672206516361 : Int) * 2098436873533 * 2098436873533 := rfl
  have hBridge37 : (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) = N3.frac (10117620247672206516361) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P02LogY ^ 2) = (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogY) := pow_two q11EdgeS000G010082P02LogY
  have hBridge39 : (q11EdgeS000G010082P02LogY ^ 2) = N3.frac (10117620247672206516361) (4403437312202951835902089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403437312202951835902089 - (10117620247672206516361 : Int) * 1) * (4403437312202951835902089 : Int) = (4393319691955279629385728 : Int) * 1 * 4403437312202951835902089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2)) = N3.frac (4393319691955279629385728) (4403437312202951835902089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15298428369956133585990899934943615117176922799405656297697737878826804646140151845150261313115120229917348176007739004006724760274916508219455816646676254639213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403437312202951835902089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15263277718848988405463239493185140106798114779203320425915623515921287844713141722061905063003738499514857340326814065635579036089592316572188970621652776779776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393319691955279629385728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 4403437312202951835902089 * (15263277718848988405463239493185140106798114779203320425915623515921287844713141722061905063003738499514857340326814065635579036089592316572188970621652776779776 : Int) = (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 15298428369956133585990899934943615117176922799405656297697737878826804646140151845150261313115120229917348176007739004006724760274916508219455816646676254639213 * (4393319691955279629385728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))) = N3.frac (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059) (15263277718848988405463239493185140106798114779203320425915623515921287844713141722061905063003738499514857340326814065635579036089592316572188970621652776779776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15263277718848988405463239493185140106798114779203320425915623515921287844713141722061905063003738499514857340326814065635579036089592316572188970621652776779776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * (7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 : Int) = (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 1 * 15263277718848988405463239493185140106798114779203320425915623515921287844713141722061905063003738499514857340326814065635579036089592316572188970621652776779776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2)))) = N3.frac (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059) (7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G010082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G010082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499462622879 : Int) * 1099511627776 - (998925245757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998925245757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998925245757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998925245757 : Int) = (1 : Int) * 1099511627776 * (998925245757 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) / q11EdgeS000G010082P02LogDown) = N3.frac (1) (998925245757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-164993344060638250078470103802813029647523895933205259935732664137601728041364687822375750633196142720551390319993261930038019140216416248 : Int) * 7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 - (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915) * (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) = (-40270472639064156082273866387006022247574640757756629003717171295089686946043025398394895746131966969154859795469074226878596423066505874361101990889768374652053 : Int) * 1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 * 7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) = N3.frac (-40270472639064156082273866387006022247574640757756629003717171295089686946043025398394895746131966969154859795469074226878596423066505874361101990889768374652053) (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40270472639064156082273866387006022247574640757756629003717171295089686946043025398394895746131966969154859795469074226878596423066505874361101990889768374652053 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840) * (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Int) = (51652232436345519041358787755186054928910831337844874980373685597459872476750280560521764759987539808073000754775502280424742560372863738024167700372202089101538527498845079931 : Int) * 419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogK : Rat) * L2.lo)) = N3.frac (51652232436345519041358787755186054928910831337844874980373685597459872476750280560521764759987539808073000754775502280424742560372863738024167700372202089101538527498845079931) (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-164993344060638250078470103802813029647523895933205259935732664137601728041364687822375750633196142720551390319993261930038019140216416248 : Int) * 7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 + (107897016342543842347009999167601545192394842776385071210064626301882236598769747101108603295965282103939018020730780333754341974068686283783059 : Int) * 1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915) * (139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280 : Int) = (-13423490879688048071200689569061121358824910773862219280094821964243951279644710730449623293819928615736165746429347597862204714226889720461161614444759052838521 : Int) * 1719729726171531295750528989842978699645661936660343244904778216576095720529772048023037991707197328233099767073661924516387381877673191915 * 7631638859424494202731619746592570053399057389601660212957811757960643922356570861030952531501869249757428670163407032817789518044796158286094485310826388389888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) = N3.frac (-13423490879688048071200689569061121358824910773862219280094821964243951279644710730449623293819928615736165746429347597862204714226889720461161614444759052838521) (139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998925245757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13423490879688048071200689569061121358824910773862219280094821964243951279644710730449623293819928615736165746429347597862204714226889720461161614444759052838521 : Int) * 998925245757 + (1 : Int) * 139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280) * (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) = (-40270472638643952473478149790831988387311325548099569495752372868191378613372387908893208271328222348317237122945728640951643371409085620975638760100095093486443 : Int) * 139913379089449060383413028687530450978982718809363770570893215562611805243203799118900796410867602912219525619662462268326141164154596235245065564031817120481280 * 998925245757 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) / q11EdgeS000G010082P02LogDown)) = N3.frac (-40270472638643952473478149790831988387311325548099569495752372868191378613372387908893208271328222348317237122945728640951643371409085620975638760100095093486443) (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40270472638643952473478149790831988387311325548099569495752372868191378613372387908893208271328222348317237122945728640951643371409085620975638760100095093486443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840) * (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Int) = (51652232436385592780375816265347524218934996813860179756931483481423885667601110331838041148753157885880525192774135779894525409243655652677509001124326957358782675122306889349 : Int) * 419740137268347181150239086062591352936948156428091311712679646687835415729611397356702389232602808736658576858987386804978423492463788705735196692095451361443840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) / q11EdgeS000G010082P02LogDown)) + ((q11EdgeS000G010082P02LogK : Rat) * L2.hi)) = N3.frac (51652232436385592780375816265347524218934996813860179756931483481423885667601110331838041148753157885880525192774135779894525409243655652677509001124326957358782675122306889349) (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418758042163 : Int) * 40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 ≤ (51652232436345519041358787755186054928910831337844874980373685597459872476750280560521764759987539808073000754775502280424742560372863738024167700372202089101538527498845079931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6818167211620420048554126750167712290543634447483280429087644047500000247652633449609804517319018453357566232374446594363131559788958074242901896140279524233291794982639763456 rfl
  have hInt115 : (51652232436345519041358787755186054928910831337844874980373685597459872476750280560521764759987539808073000754775502280424742560372863738024167700372202089101538527498845079931 : Int) * 1099511627776 < ((1418758042163 : Int)+1) * 40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33211371636145233671370712847781444750715001686482336914116820549041920960691959346401394406993840961378092113705130546919753371056663865009493418276172059766708205017360236543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogK : Rat) * L2.lo))) = N3.frac (1418758042163) 1099511627776 := root129_rdn_cert (1418758042163 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418758042165 : Int)-1) * 40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 < (51652232436385592780375816265347524218934996813860179756931483481423885667601110331838041148753157885880525192774135779894525409243655652677509001124326957358782675122306889349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10850170381538385718866542822523776158854639475329980629163690328889671299548926988398337665889575083399014551959042540251268211618296482248493570055892997555427796338106957823 rfl
  have hInt119 : (51652232436385592780375816265347524218934996813860179756931483481423885667601110331838041148753157885880525192774135779894525409243655652677509001124326957358782675122306889349 : Int) * 1099511627776 ≤ (1418758042165 : Int) * 40029538847765653719924839597949157041258636133965617343204464596541921208344592796011198924312859414735658346079577141282884930845621939252395314416451584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29179368466227268001058296775425380882403996658635636714040774267652249908795665807612861258423284331336643794120534601031616719227325457003901744360558586444572203661893042176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) / q11EdgeS000G010082P02LogDown)) + ((q11EdgeS000G010082P02LogK : Rat) * L2.hi))) = N3.frac (1418758042165) 1099511627776 := root129_rup_cert (1418758042165 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P02LogPositive.lo = N3.frac (1418758042163) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082P02LogPositive.hi = N3.frac (1418758042165) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418758042163 : Int) * 1099511627776 = (1418758042163 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogK : Rat) * L2.lo))) = q11EdgeS000G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418758042165 : Int) * 1099511627776 = (1418758042165 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P02LogY * q11EdgeS000G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P02LogY) * q11EdgeS000G010082P02LogP6) / ((1 : Rat) - (q11EdgeS000G010082P02LogY ^ 2))))) + ((q11EdgeS000G010082P02LogUp - q11EdgeS000G010082P02LogDown) / q11EdgeS000G010082P02LogDown)) + ((q11EdgeS000G010082P02LogK : Rat) * L2.hi))) = q11EdgeS000G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P02LogValue : QI := ⟨((1418758042163 : Rat) / 1099511627776), ((1418758042165 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P02LogValue_exact : logI q11EdgeS000G010082P02LogArgument = q11EdgeS000G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P02LogArgument q11EdgeS000G010082P02LogK q11EdgeS000G010082P02LogPositive q11EdgeS000G010082P02LogValue q11EdgeS000G010082P02LogK_exact q11EdgeS000G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02LogArgument = N3.frac (90863507522872244337627904320236899934665241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (90863507522872244337627904320236899934665241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90863507522872244337627904320236899934665240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P02LogPositive.lo = N3.frac (1418758042163) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082P02LogPositive.hi = N3.frac (1418758042165) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082P02LogValue.lo = N3.frac (1418758042163) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082P02LogValue.hi = N3.frac (1418758042165) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418758042163 : Int) * 1099511627776 = (1418758042163 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082P02LogPositive.lo = q11EdgeS000G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418758042165 : Int) * 1099511627776 = (1418758042165 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082P02LogPositive.hi = q11EdgeS000G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P02AtanMagnitude : Rat := ((9531789140016246364421 : Rat) / 92213410850000000000)
def q11EdgeS000G010082P02AtanReduced : Rat := ((92213410850000000000 : Rat) / 9531789140016246364421)
def q11EdgeS000G010082P02AtanRatio : Rat := ((92213410850000000000 : Rat) / 9531789140016246364421)
def q11EdgeS000G010082P02AtanDown : Rat := ((10637008013 : Rat) / 1099511627776)
def q11EdgeS000G010082P02AtanUp : Rat := ((5318504007 : Rat) / 549755813888)
def q11EdgeS000G010082P02AtanIndex : Nat := 0
theorem q11EdgeS000G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P02AtanArgument = q11EdgeS000G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P02AtanArgument = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (9531789140016246364421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531789140016246364421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P02AtanMagnitude = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531789140016246364421 : Int) * 92213410850000000000 = (9531789140016246364421 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P02AtanArgument = q11EdgeS000G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P02AtanMagnitude = q11EdgeS000G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P02AtanMagnitude = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (9531789140016246364421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9439575729166246364420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (9531789140016246364421 : Int) = (92213410850000000000 : Int) * 1 * (9531789140016246364421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P02AtanMagnitude) = N3.frac (92213410850000000000) (9531789140016246364421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P02AtanReduced = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hInt14 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 9531789140016246364421 = (92213410850000000000 : Int) * 9531789140016246364421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P02AtanMagnitude) = q11EdgeS000G010082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P02AtanIndex_exact : atIdx q11EdgeS000G010082P02AtanReduced = q11EdgeS000G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P02AtanReduced = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531789140016246364421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531789140016246364420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 9531789140016246364421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8794081853216246364420 rfl
  have hBridge13 : q11EdgeS000G010082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P02AtanIndex]
theorem q11EdgeS000G010082P02AtanRatio_exact : (q11EdgeS000G010082P02AtanReduced - (q11EdgeS000G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P02AtanReduced * ((q11EdgeS000G010082P02AtanIndex : Rat) / 4)) = q11EdgeS000G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P02AtanReduced = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 9531789140016246364421) * (9531789140016246364421 : Int) = (92213410850000000000 : Int) * 9531789140016246364421 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P02AtanReduced - ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (9531789140016246364421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531789140016246364421 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P02AtanReduced * ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P02AtanReduced * ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (9531789140016246364421 : Int) = (92213410850000000000 : Int) * 9531789140016246364421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P02AtanReduced - ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P02AtanReduced * ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (9531789140016246364421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P02AtanRatio = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hInt35 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531789140016246364421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 9531789140016246364421 = (92213410850000000000 : Int) * 9531789140016246364421 := rfl
  have hBridge38 : ((q11EdgeS000G010082P02AtanReduced - ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P02AtanReduced * ((q11EdgeS000G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P02AtanDown_exact : rdn q11EdgeS000G010082P02AtanRatio = q11EdgeS000G010082P02AtanDown := by
  have hBridge1 : q11EdgeS000G010082P02AtanRatio = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hInt2 : 0 < (9531789140016246364421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10637008013 : Int) * 9531789140016246364421 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5881368241071704894527 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((10637008013 : Int)+1) * 9531789140016246364421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3650420898944541469893 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P02AtanRatio) = N3.frac (10637008013) 1099511627776 := root129_rdn_cert (10637008013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10637008013 : Int) * 1099511627776 = (10637008013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P02AtanRatio) = q11EdgeS000G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P02AtanUp_exact : rup q11EdgeS000G010082P02AtanRatio = q11EdgeS000G010082P02AtanUp := by
  have hBridge1 : q11EdgeS000G010082P02AtanRatio = N3.frac (92213410850000000000) (9531789140016246364421) := rfl
  have hInt2 : 0 < (9531789140016246364421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10637008014 : Int)-1) * 9531789140016246364421 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5881368241071704894526 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (10637008014 : Int) * 9531789140016246364421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3650420898944541469894 rfl
  have hBridge5 : (rup q11EdgeS000G010082P02AtanRatio) = N3.frac (10637008014) 1099511627776 := root129_rup_cert (10637008014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P02AtanUp = N3.frac (5318504007) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10637008014 : Int) * 549755813888 = (5318504007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P02AtanRatio) = q11EdgeS000G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P02AtanH0 : Rat := ((8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G010082P02AtanH1 : Rat := ((2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G010082P02AtanH2 : Rat := ((1224343167176466644048920072703450713115547376396051558258568016934663026013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082P02AtanH3 : Rat := ((144678130453619787286924168278492483626821310421679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082P02AtanH4 : Rat := ((13297165702305703285894415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P02AtanP1 : Rat := ((113145939468626208169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P02AtanP2 : Rat := ((12802003618238025946192474364854922332561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P02AtanP3 : Rat := ((1448494726466293383769015338796956470735383510282058232890809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P02AtanP4 : Rat := ((163891296641379507972724516637550758194697572874451023016601042127119541080818721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P02AtanP5 : Rat := ((18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P02AtanP6 : Rat := ((2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P02AtanH6_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 6 0 = q11EdgeS000G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P02AtanH5_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 5 1 = q11EdgeS000G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-113145939468626208169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH6)) = q11EdgeS000G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 5 0 q11EdgeS000G010082P02AtanH6 q11EdgeS000G010082P02AtanH5 q11EdgeS000G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c1adaf178956ae63 : q11EdgeS000G010082P02AtanH4 = N3.frac (13297165702305703285894415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanH4_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 4 2 = q11EdgeS000G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH4 = N3.frac (13297165702305703285894415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1adaf178956ae63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-113145939468626208169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-113145939468626208169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH5) = N3.frac (-113145939468626208169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-113145939468626208169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297165702305703285894415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH5)) = N3.frac (13297165702305703285894415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297165702305703285894415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297165702305703285894415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH5)) = q11EdgeS000G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 4 1 q11EdgeS000G010082P02AtanH5 q11EdgeS000G010082P02AtanH4 q11EdgeS000G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d51f7d608c7365bc : q11EdgeS000G010082P02AtanH3 = N3.frac (144678130453619787286924168278492483626821310421679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanH3_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 3 3 = q11EdgeS000G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH3 = N3.frac (144678130453619787286924168278492483626821310421679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51f7d608c7365bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH4 = N3.frac (13297165702305703285894415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1adaf178956ae63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-113145939468626208169 : Int) * (13297165702305703285894415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1504520305657373605804308631362188445144476135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH4) = N3.frac (-1504520305657373605804308631362188445144476135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1504520305657373605804308631362188445144476135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678130453619787286924168278492483626821310421679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH4)) = N3.frac (144678130453619787286924168278492483626821310421679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144678130453619787286924168278492483626821310421679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678130453619787286924168278492483626821310421679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH4)) = q11EdgeS000G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 3 2 q11EdgeS000G010082P02AtanH4 q11EdgeS000G010082P02AtanH3 q11EdgeS000G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de3f16a9cb518cb3 : q11EdgeS000G010082P02AtanH2 = N3.frac (1224343167176466644048920072703450713115547376396051558258568016934663026013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanH2_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 2 4 = q11EdgeS000G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH2 = N3.frac (1224343167176466644048920072703450713115547376396051558258568016934663026013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3f16a9cb518cb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH3 = N3.frac (144678130453619787286924168278492483626821310421679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51f7d608c7365bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-113145939468626208169 : Int) * (144678130453619787286924168278492483626821310421679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-16369742990739270461019062278363670579792827750475943941016112224495751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH3) = N3.frac (-16369742990739270461019062278363670579792827750475943941016112224495751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-16369742990739270461019062278363670579792827750475943941016112224495751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224343167176466644048920072703450713115547376396051558258568016934663026013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH3)) = N3.frac (1224343167176466644048920072703450713115547376396051558258568016934663026013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224343167176466644048920072703450713115547376396051558258568016934663026013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224343167176466644048920072703450713115547376396051558258568016934663026013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH3)) = q11EdgeS000G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 2 3 q11EdgeS000G010082P02AtanH3 q11EdgeS000G010082P02AtanH2 q11EdgeS000G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5d216275e99ea76 : q11EdgeS000G010082P02AtanH1 = N3.frac (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanH1_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 1 5 = q11EdgeS000G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH1 = N3.frac (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5d216275e99ea76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH2 = N3.frac (1224343167176466644048920072703450713115547376396051558258568016934663026013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de3f16a9cb518cb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-113145939468626208169 : Int) * (1224343167176466644048920072703450713115547376396051558258568016934663026013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-138529457882174593074625449053934242486048131890435692812936737601576876358691223707235600100197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH2) = N3.frac (-138529457882174593074625449053934242486048131890435692812936737601576876358691223707235600100197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-138529457882174593074625449053934242486048131890435692812936737601576876358691223707235600100197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH2)) = N3.frac (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH2)) = q11EdgeS000G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 1 4 q11EdgeS000G010082P02AtanH2 q11EdgeS000G010082P02AtanH1 q11EdgeS000G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46908d54d1c6f97c : q11EdgeS000G010082P02AtanH0 = N3.frac (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanH0_exact : hsum (-q11EdgeS000G010082P02AtanDown ^ 2) 0 6 = q11EdgeS000G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge8 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (-113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P02AtanH0 = N3.frac (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46908d54d1c6f97c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P02AtanH1 = N3.frac (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5d216275e99ea76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-113145939468626208169 : Int) * (2466926497030768970573175445176778758123637675190043513596020120297062206400281144052813974811645083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-279122716106593477202728403958240405001925232164459605809821501412520768948815115563530498325405409141082248231303283027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH1) = N3.frac (-279122716106593477202728403958240405001925232164459605809821501412520768948815115563530498325405409141082248231303283027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-279122716106593477202728403958240405001925232164459605809821501412520768948815115563530498325405409141082248231303283027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH1)) = N3.frac (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P02AtanDown ^ 2)) * q11EdgeS000G010082P02AtanH1)) = q11EdgeS000G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P02AtanDown ^ 2) 0 5 q11EdgeS000G010082P02AtanH1 q11EdgeS000G010082P02AtanH0 q11EdgeS000G010082P02AtanH1_exact hBridge33
theorem q11EdgeS000G010082P02AtanP0_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c14a5be691b5fde9 : q11EdgeS000G010082P02AtanP1 = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP1_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP1 = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c14a5be691b5fde9
  have hBridge2 : q11EdgeS000G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP0 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113145939468626208169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (113145939468626208169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP0 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 0 q11EdgeS000G010082P02AtanP0 q11EdgeS000G010082P02AtanP1 q11EdgeS000G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_35d5b6dff6d897d9 : q11EdgeS000G010082P02AtanP2 = N3.frac (12802003618238025946192474364854922332561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP2_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP2 = N3.frac (12802003618238025946192474364854922332561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35d5b6dff6d897d9
  have hBridge2 : q11EdgeS000G010082P02AtanP1 = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c14a5be691b5fde9
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113145939468626208169 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12802003618238025946192474364854922332561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP1 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (12802003618238025946192474364854922332561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12802003618238025946192474364854922332561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12802003618238025946192474364854922332561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP1 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 1 q11EdgeS000G010082P02AtanP1 q11EdgeS000G010082P02AtanP2 q11EdgeS000G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e804f851c521e500 : q11EdgeS000G010082P02AtanP3 = N3.frac (1448494726466293383769015338796956470735383510282058232890809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP3_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP3 = N3.frac (1448494726466293383769015338796956470735383510282058232890809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e804f851c521e500
  have hBridge2 : q11EdgeS000G010082P02AtanP2 = N3.frac (12802003618238025946192474364854922332561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35d5b6dff6d897d9
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12802003618238025946192474364854922332561 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1448494726466293383769015338796956470735383510282058232890809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP2 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (1448494726466293383769015338796956470735383510282058232890809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448494726466293383769015338796956470735383510282058232890809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1448494726466293383769015338796956470735383510282058232890809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP2 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 2 q11EdgeS000G010082P02AtanP2 q11EdgeS000G010082P02AtanP3 q11EdgeS000G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_14d87475cb005a01 : q11EdgeS000G010082P02AtanP4 = N3.frac (163891296641379507972724516637550758194697572874451023016601042127119541080818721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP4_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP4 = N3.frac (163891296641379507972724516637550758194697572874451023016601042127119541080818721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d87475cb005a01
  have hBridge2 : q11EdgeS000G010082P02AtanP3 = N3.frac (1448494726466293383769015338796956470735383510282058232890809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e804f851c521e500
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448494726466293383769015338796956470735383510282058232890809 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (163891296641379507972724516637550758194697572874451023016601042127119541080818721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP3 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (163891296641379507972724516637550758194697572874451023016601042127119541080818721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163891296641379507972724516637550758194697572874451023016601042127119541080818721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (163891296641379507972724516637550758194697572874451023016601042127119541080818721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP3 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 3 q11EdgeS000G010082P02AtanP3 q11EdgeS000G010082P02AtanP4 q11EdgeS000G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc412562eb1ccf55 : q11EdgeS000G010082P02AtanP5 = N3.frac (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP5_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP5 = N3.frac (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc412562eb1ccf55
  have hBridge2 : q11EdgeS000G010082P02AtanP4 = N3.frac (163891296641379507972724516637550758194697572874451023016601042127119541080818721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d87475cb005a01
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163891296641379507972724516637550758194697572874451023016601042127119541080818721 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP4 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP4 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 4 q11EdgeS000G010082P02AtanP4 q11EdgeS000G010082P02AtanP5 q11EdgeS000G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2f4102e7157ac3c : q11EdgeS000G010082P02AtanP6 = N3.frac (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanP6_exact : (q11EdgeS000G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P02AtanP6 = N3.frac (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2f4102e7157ac3c
  have hBridge2 : q11EdgeS000G010082P02AtanP5 = N3.frac (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc412562eb1ccf55
  have hBridge3 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637008013 : Int) * (10637008013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (113145939468626208169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P02AtanDown ^ 2) = (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanDown) := pow_two q11EdgeS000G010082P02AtanDown
  have hBridge10 : (q11EdgeS000G010082P02AtanDown ^ 2) = N3.frac (113145939468626208169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18543634729220187581882345665833597703979767235952817526585470313624188151524169695211520200298331849 : Int) * (113145939468626208169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P02AtanP5 * (q11EdgeS000G010082P02AtanDown ^ 2)) = N3.frac (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P02AtanP5 * (q11EdgeS000G010082P02AtanDown ^ 2)) = q11EdgeS000G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P02AtanDown ^ 2) 5 q11EdgeS000G010082P02AtanP5 q11EdgeS000G010082P02AtanP6 q11EdgeS000G010082P02AtanP5_exact hBridge19
def q11EdgeS000G010082P02AtanSeries : QI := ⟨((1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Rat) / (45045 * 2 ^ 520)), ((1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G010082P02AtanShifted : QI := ⟨((1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Rat) / (45045 * 2 ^ 520)), ((1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G010082P02AtanPositive : QI := ⟨((4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G010082P02AtanValue : QI := ⟨((214559018749 : Rat) / 137438953472), ((858236074997 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a0936830c7dc8c51 : q11EdgeS000G010082P02AtanSeries.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbf4dad379a9f1d4 : q11EdgeS000G010082P02AtanSeries.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanSeries_exact : atser q11EdgeS000G010082P02AtanRatio = q11EdgeS000G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P02AtanRatio q11EdgeS000G010082P02AtanDown q11EdgeS000G010082P02AtanUp q11EdgeS000G010082P02AtanH0 q11EdgeS000G010082P02AtanP6 q11EdgeS000G010082P02AtanSeries
    q11EdgeS000G010082P02AtanDown_exact q11EdgeS000G010082P02AtanUp_exact q11EdgeS000G010082P02AtanH0_exact q11EdgeS000G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02AtanDown = N3.frac (10637008013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P02AtanUp = N3.frac (5318504007) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P02AtanH0 = N3.frac (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46908d54d1c6f97c
  have hBridge7 : q11EdgeS000G010082P02AtanP6 = N3.frac (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2f4102e7157ac3c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10637008013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10637008013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10637008013 : Int) * (8947216704855031669680557202586477904147428646921095012352424848911931489519405924276157618617352180516263408637338761264813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (95171615783590427873760856114217229791863644450645435425127077097856529585324946335525159814083773124994516354494065814569309895946569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) = N3.frac (95171615783590427873760856114217229791863644450645435425127077097856529585324946335525159814083773124994516354494065814569309895946569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10637008013 : Int) * (2098136972600662090533654960667747482827985269452738939220961309667347564480094974889840118903297985060665847972916674481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) = N3.frac (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat)) = N3.frac (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((95171615783590427873760856114217229791863644450645435425127077097856529585324946335525159814083773124994516354494065814569309895946569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) - ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat))) = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((95171615783590427873760856114217229791863644450645435425127077097856529585324946335525159814083773124994516354494065814569309895946569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22317899789924804106111819262800029805501859211814748221290485428494550407830804426904263137063253439217056916003354473435709616253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1495720506997933273750787066993135207395502369528243673174013872674110103422816963159487413852309240980805282823384608769416516892588809023912907744625434348517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) + ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat))) = N3.frac (1495720506997933273750787066993135207395502369528243673174013872674110103422816963159487413852309240980805282823384608769416516892588809023912907744625434348517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5318504007 : Int) * 1099511627776 - (10637008013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P02AtanUp - q11EdgeS000G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1495720506997933273750787066993135207395502369528243673174013872674110103422816963159487413852309240980805282823384608769416516892588809023912907744625434348517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) + ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P02AtanUp - q11EdgeS000G010082P02AtanDown)) = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P02AtanSeries.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0936830c7dc8c51
  have hBridge52 : q11EdgeS000G010082P02AtanSeries.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf4dad379a9f1d4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) - ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat))) = q11EdgeS000G010082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanH0) + ((q11EdgeS000G010082P02AtanDown * q11EdgeS000G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P02AtanUp - q11EdgeS000G010082P02AtanDown)) = q11EdgeS000G010082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7098e998d50673f3 : q11EdgeS000G010082P02AtanShifted.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6d528dd480ec82a : q11EdgeS000G010082P02AtanShifted.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanShifted_exact : atanS q11EdgeS000G010082P02AtanReduced = q11EdgeS000G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P02AtanReduced q11EdgeS000G010082P02AtanRatio q11EdgeS000G010082P02AtanIndex q11EdgeS000G010082P02AtanSeries q11EdgeS000G010082P02AtanShifted
    q11EdgeS000G010082P02AtanIndex_exact q11EdgeS000G010082P02AtanRatio_exact q11EdgeS000G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02AtanSeries.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0936830c7dc8c51
  have hBridge5 : q11EdgeS000G010082P02AtanSeries.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf4dad379a9f1d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P02AtanSeries.lo) = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P02AtanSeries.hi) = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P02AtanShifted.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7098e998d50673f3
  have hBridge17 : q11EdgeS000G010082P02AtanShifted.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d528dd480ec82a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P02AtanSeries.lo) = q11EdgeS000G010082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P02AtanSeries.hi) = q11EdgeS000G010082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e0fb8563c6440a2 : q11EdgeS000G010082P02AtanPositive.lo = N3.frac (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4d5cc1968d2a7f9 : q11EdgeS000G010082P02AtanPositive.hi = N3.frac (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P02AtanPositive_exact : atanP q11EdgeS000G010082P02AtanMagnitude = q11EdgeS000G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P02AtanMagnitude q11EdgeS000G010082P02AtanReduced q11EdgeS000G010082P02AtanShifted q11EdgeS000G010082P02AtanPositive
    q11EdgeS000G010082P02AtanReduced_exact q11EdgeS000G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02AtanMagnitude = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (9531789140016246364421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9439575729166246364420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P02AtanShifted.lo = N3.frac (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7098e998d50673f3
  have hBridge24 : q11EdgeS000G010082P02AtanShifted.hi = N3.frac (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6d528dd480ec82a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1495720507138552437199770937055719254611535545770689276510357498164560828669141833134623756210628429393300278664279012881780278220914263088386448556247275326437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P02AtanShifted.hi) = N3.frac (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1495720506997933273750786912330089663216609914173336181969807320546225765546611789616423394385074914713330604376841068921070183118384381120666406835157793715227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P02AtanShifted.lo) = N3.frac (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P02AtanPositive.lo = N3.frac (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e0fb8563c6440a2
  have hBridge46 : q11EdgeS000G010082P02AtanPositive.hi = N3.frac (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d5cc1968d2a7f9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P02AtanShifted.hi) = q11EdgeS000G010082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P02AtanShifted.lo) = q11EdgeS000G010082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P02AtanValue_exact : atanI q11EdgeS000G010082P02AtanArgument = q11EdgeS000G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P02AtanArgument q11EdgeS000G010082P02AtanMagnitude q11EdgeS000G010082P02AtanPositive q11EdgeS000G010082P02AtanValue
    q11EdgeS000G010082P02AtanMagnitude_exact q11EdgeS000G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02AtanArgument = N3.frac (9531789140016246364421) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (9531789140016246364421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531789140016246364421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P02AtanPositive.lo = N3.frac (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e0fb8563c6440a2
  have hBridge10 : q11EdgeS000G010082P02AtanPositive.hi = N3.frac (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4d5cc1968d2a7f9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716472149992 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2717539834133090657419461145910538831717681896966546162894563899290633457704111474666341607575814580632442245060742305422352237222595514508539827562195072960112748749737951232 rfl
  have hInt13 : (4603745991048496014618560496945765710241715123696215609495678613883325600089924533228351443213328215891487810445994740493034836198389552185966606130718882777701405180560061807 : Int) * 1099511627776 < ((1716472149992 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 231457764520543553275421451961445244514290922313650905950933294227173479476859831827996418600592474544791568669776562549851589199592636093203842943073765439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P02AtanPositive.lo) = N3.frac (1716472149992) 1099511627776 := root129_rdn_cert (1716472149992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716472149994 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2717539850345379650954476521665122103339435673528228490488319627790110560229967325911609315062380165611680114686589404653711778750080880819037900815360059065878453218101428223 rfl
  have hInt17 : (4603745991051178112324822056455559714260943580867348774630495822370945439634944904852644433775117195552468443644187832744489969178146918749638203451174578352701281064824687249 : Int) * 1099511627776 ≤ (1716472149994 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 231457748308254559740406076206861972892537145751968578357177565727696376951003980582728711114026889565553699043929463318492047672107269782705769689908779334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G010082P02AtanPositive.hi) = N3.frac (1716472149994) 1099511627776 := root129_rup_cert (1716472149994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P02AtanValue.lo = N3.frac (214559018749) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G010082P02AtanValue.hi = N3.frac (858236074997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716472149992 : Int) * 137438953472 = (214559018749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P02AtanPositive.lo) = q11EdgeS000G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716472149994 : Int) * 549755813888 = (858236074997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P02AtanPositive.hi) = q11EdgeS000G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P02 : EV := ⟨⟨((-712029816135 : Rat) / 1099511627776), ((-178007454033 : Rat) / 274877906944)⟩, ⟨((1418758042163 : Rat) / 2199023255552), ((1418758042165 : Rat) / 2199023255552)⟩, ⟨((214559018749 : Rat) / 137438953472), ((858236074997 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G010082P02AtU_exact : edge q11EdgeS000G010082P02U q11EdgeS000G010082Y = q11EdgeS000G010082P02 := by
  refine q11Edge082_exact q11EdgeS000G010082P02U q11EdgeS000G010082Y q11EdgeS000G010082P02LogArgument q11EdgeS000G010082P02AtanArgument q11EdgeS000G010082P02LogValue q11EdgeS000G010082P02AtanValue q11EdgeS000G010082P02
    q11EdgeS000G010082P02LogArgument_exact q11EdgeS000G010082P02AtanArgument_exact q11EdgeS000G010082P02LogValue_exact q11EdgeS000G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P02U = N3.frac (9531789140016246364421) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (9531789140016246364421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531789140016246364421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P02LogValue.lo = N3.frac (1418758042163) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082P02LogValue.hi = N3.frac (1418758042165) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418758042163 : Int) * (2199023255552 : Int) = (1418758042163 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) = N3.frac (1418758042163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418758042165 : Int) * (2199023255552 : Int) = (1418758042165 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) = N3.frac (1418758042165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P02AtanValue.lo = N3.frac (214559018749) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G010082P02AtanValue.hi = N3.frac (858236074997) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418758042163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780265213389 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780265213389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531789140016246364421 : Int) * (-780265213389 : Int) * (10995829421420319227222467543040000 : Int) = (-7437323487313729268461747022432769 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7437323487313729268461747022432769) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073811466935578049533444096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (214559018749 : Int) * (1073811466935578049533444096 : Int) = (30914404605428734416640625 : Int) * 1000064860038066329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.lo) = N3.frac (30914404605428734416640625) (1073811466935578049533444096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073811466935578049533444096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7437323487313729268461747022432769 : Int) * 1073811466935578049533444096 + (30914404605428734416640625 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-7120759984154139028035347022432769 : Int) * 10995829421420319227222467543040000 * 1073811466935578049533444096 := rfl
  have hBridge57 : ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.lo)) = N3.frac (-7120759984154139028035347022432769) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418758042165 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780265213387 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780265213387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531789140016246364421 : Int) * (-780265213387 : Int) * (10995829421420319227222467543040000 : Int) = (-7437323487294665690181714529703927 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7437323487294665690181714529703927) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (858236074997 : Int) * (4295245867742312198133776384 : Int) = (123657618421859021121015625 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.hi) = N3.frac (123657618421859021121015625) (4295245867742312198133776384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7437323487294665690181714529703927 : Int) * 4295245867742312198133776384 + (123657618421859021121015625 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-7120759984134706596111914529703927 : Int) * 10995829421420319227222467543040000 * 4295245867742312198133776384 := rfl
  have hBridge77 : ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.hi)) = N3.frac (-7120759984134706596111914529703927) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-712029816135 : Int) * 10995829421420319227222467543040000 ≤ (-7120759984154139028035347022432769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6211960709263947511687768237408256 rfl
  have hInt80 : (-7120759984154139028035347022432769 : Int) * 1099511627776 < ((-712029816135 : Int)+1) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4783868712156371715534699305631743 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.lo))) = N3.frac (-712029816135) 1099511627776 := root129_rdn_cert (-712029816135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-712029816132 : Int)-1) * 10995829421420319227222467543040000 < (-7120759984134706596111914529703927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5586486722202875734781184754843647 rfl
  have hInt84 : (-7120759984134706596111914529703927 : Int) * 1099511627776 ≤ (-712029816132 : Int) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5409342699217443492441282788196352 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.hi))) = N3.frac (-712029816132) 1099511627776 := root129_rup_cert (-712029816132 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P02.g.lo = N3.frac (-712029816135) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-712029816135 : Int) * 1099511627776 = (-712029816135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.lo))) = q11EdgeS000G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P02.g.hi = N3.frac (-178007454033) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-712029816132 : Int) * 274877906944 = (-178007454033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P02AtanValue.hi))) = q11EdgeS000G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P02.l.lo = N3.frac (1418758042163) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418758042163 : Int) * 2199023255552 = (1418758042163 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.lo) = q11EdgeS000G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P02.l.hi = N3.frac (1418758042165) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418758042165 : Int) * 2199023255552 = (1418758042165 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P02LogValue.hi) = q11EdgeS000G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P02.a.lo = N3.frac (214559018749) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214559018749 : Int) * 137438953472 = (214559018749 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G010082P02AtanValue.lo = q11EdgeS000G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P02.a.hi = N3.frac (858236074997) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858236074997 : Int) * 549755813888 = (858236074997 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G010082P02AtanValue.hi = q11EdgeS000G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P02_exact : edge (q11EdgeS000G010082X - pinnedEdge 2) q11EdgeS000G010082Y = q11EdgeS000G010082P02 := by
  rw [q11EdgeS000G010082P02U_exact]
  exact q11EdgeS000G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
