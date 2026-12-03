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
def q11EdgeS000G010082P00U : Rat := ((10781870215063829275671 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082P00LogArgument : Rat := ((116257228647621135055130932254962684512500241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082P00AtanArgument : Rat := ((10781870215063829275671 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082P00U_exact : q11EdgeS000G010082X - pinnedEdge 0 = q11EdgeS000G010082P00U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (8 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (10781870215063829275671 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 0) = N3.frac (10781870215063829275671) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P00U = N3.frac (10781870215063829275671) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781870215063829275671 : Int) * 5000324300190331645000 = (10781870215063829275671 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 0) = q11EdgeS000G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P00LogArgument_exact : q11EdgeS000G010082P00U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P00LogArgument := by
  have hBridge1 : q11EdgeS000G010082P00U = N3.frac (10781870215063829275671) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781870215063829275671 : Int) * (10781870215063829275671 : Int) * (25003243107073929899141173135088406025000000 : Int) = (116248725334480544157408432254962684512500241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082P00U * q11EdgeS000G010082P00U) = N3.frac (116248725334480544157408432254962684512500241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00U ^ 2) = (q11EdgeS000G010082P00U * q11EdgeS000G010082P00U) := pow_two q11EdgeS000G010082P00U
  have hBridge8 : (q11EdgeS000G010082P00U ^ 2) = N3.frac (116248725334480544157408432254962684512500241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116248725334480544157408432254962684512500241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P00U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P00LogArgument = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 = (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P00U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P00AtanArgument_exact : q11EdgeS000G010082P00U / q11EdgeS000G010082Y = q11EdgeS000G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P00U = N3.frac (10781870215063829275671) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781870215063829275671 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (10781870215063829275671 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P00U / q11EdgeS000G010082Y) = N3.frac (10781870215063829275671) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P00AtanArgument = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781870215063829275671 : Int) * 92213410850000000000 = (10781870215063829275671 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P00U / q11EdgeS000G010082Y) = q11EdgeS000G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P00LogK : Int := 2
def q11EdgeS000G010082P00LogDown : Rat := ((639047973515 : Rat) / 549755813888)
def q11EdgeS000G010082P00LogUp : Rat := ((1278095947031 : Rat) / 1099511627776)
def q11EdgeS000G010082P00LogY : Rat := ((89292159627 : Rat) / 1188803787403)
theorem q11EdgeS000G010082P00LogK_exact : logRed q11EdgeS000G010082P00LogArgument = q11EdgeS000G010082P00LogK := by
  have hBridge1 : q11EdgeS000G010082P00LogArgument = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9096667907919884196331302166904405434906639 : Int) * 116257228647621135055130932254962684512500241 + (42296649133620424126234349140220410397413052 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P00LogArgument.num = (116257228647621135055130932254962684512500241 : Int) ∧ q11EdgeS000G010082P00LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-9096667907919884196331302166904405434906639) (42296649133620424126234349140220410397413052) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116257228647621135055130932254962684512500241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116257228647621135055130932254962684512500241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116257228647621135055130932254962684512500241 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116257228647621135055130932254962684512500241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P00LogArgument / pow2z (2 : Int)) = N3.frac (116257228647621135055130932254962684512500241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116257228647621135055130932254962684512500241 : Int) * 3 ≤ (4 : Int) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51280203770319473220865973396526442862499277 rfl
  have hBridge42 : (q11EdgeS000G010082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100012972428295719596564692540353624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100012972428295719596564692540353624099999999 rfl
  have hInt45 : (2 : Int) * 100012972428295719596564692540353624100000000 ≤ (116257228647621135055130932254962684512500241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148745741086271965972263411684180805337500723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116257228647621135055130932254962684512500241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G010082P00LogDown_exact : rdn (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK) = q11EdgeS000G010082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogArgument = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116257228647621135055130932254962684512500241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK) = N3.frac (116257228647621135055130932254962684512500241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278095947030 : Int) * 100012972428295719596564692540353624100000000 ≤ (116257228647621135055130932254962684512500241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44636807941066577438361817295753578502294016 rfl
  have hInt18 : (116257228647621135055130932254962684512500241 : Int) * 1099511627776 < ((1278095947030 : Int)+1) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55376164487229142158202875244600045597705983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK)) = N3.frac (1278095947030) 1099511627776 := root129_rdn_cert (1278095947030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P00LogDown = N3.frac (639047973515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278095947030 : Int) * 549755813888 = (639047973515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK)) = q11EdgeS000G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P00LogUp_exact : rup (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK) = q11EdgeS000G010082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogArgument = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116257228647621135055130932254962684512500241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (116257228647621135055130932254962684512500241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK) = N3.frac (116257228647621135055130932254962684512500241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100012972428295719596564692540353624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278095947031 : Int)-1) * 100012972428295719596564692540353624100000000 < (116257228647621135055130932254962684512500241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44636807941066577438361817295753578502294015 rfl
  have hInt18 : (116257228647621135055130932254962684512500241 : Int) * 1099511627776 ≤ (1278095947031 : Int) * 100012972428295719596564692540353624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55376164487229142158202875244600045597705984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK)) = N3.frac (1278095947031) 1099511627776 := root129_rup_cert (1278095947031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P00LogUp = N3.frac (1278095947031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278095947031 : Int) * 1099511627776 = (1278095947031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P00LogArgument / pow2z q11EdgeS000G010082P00LogK)) = q11EdgeS000G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P00LogY_exact : logCoordinate q11EdgeS000G010082P00LogDown = q11EdgeS000G010082P00LogY := by
  have hBridge1 : q11EdgeS000G010082P00LogDown = N3.frac (639047973515) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639047973515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89292159627 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P00LogDown - (1 : Rat)) = N3.frac (89292159627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639047973515 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188803787403 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P00LogDown + (1 : Rat)) = N3.frac (1188803787403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89292159627 : Int) * 549755813888 * (1188803787403 : Int) = (89292159627 : Int) * 549755813888 * (1188803787403 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P00LogDown - (1 : Rat)) / (q11EdgeS000G010082P00LogDown + (1 : Rat))) = N3.frac (89292159627) (1188803787403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P00LogDown = ((q11EdgeS000G010082P00LogDown - (1 : Rat)) / (q11EdgeS000G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P00LogDown = N3.frac (89292159627) (1188803787403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt23 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89292159627 : Int) * 1188803787403 = (89292159627 : Int) * 1188803787403 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P00LogDown = q11EdgeS000G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P00LogH0 : Rat := ((197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388 : Rat) / 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715)
def q11EdgeS000G010082P00LogH1 : Rat := ((140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411 : Rat) / 418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905)
def q11EdgeS000G010082P00LogH2 : Rat := ((19838708036116913643394112075480723847130176480906540843444241011925423648 : Rat) / 98793671274174846763375538666911183791556750295873941669923495068140047515)
def q11EdgeS000G010082P00LogH3 : Rat := ((2006092583437243759909393785448622907347319085301 : Rat) / 13981016883072219758224641502374115502946010554967)
def q11EdgeS000G010082P00LogH4 : Rat := ((1419777882028961115940060 : Rat) / 12719290004493454993359681)
def q11EdgeS000G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P00LogP1 : Rat := ((7973089770853648779129 : Rat) / 1413254444943717221484409)
def q11EdgeS000G010082P00LogP2 : Rat := ((63570160494091089596821555058768432225998641 : Rat) / 1997288126153174251174948786053445071849430079281)
def q11EdgeS000G010082P00LogP3 : Rat := ((506850596366962401807386811207402409094837018607051689702463163689 : Rat) / 2822676322119281336096443961911748108330192865596398333426385573375429929)
def q11EdgeS000G010082P00LogP4 : Rat := ((4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881 : Rat) / 3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961)
def q11EdgeS000G010082P00LogP5 : Rat := ((32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649 : Rat) / 5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049)
def q11EdgeS000G010082P00LogP6 : Rat := ((256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721 : Rat) / 7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041)
theorem q11EdgeS000G010082P00LogH6_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 6 0 = q11EdgeS000G010082P00LogH6 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P00LogH5_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 5 1 = q11EdgeS000G010082P00LogH5 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1413254444943717221484409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH6)) = q11EdgeS000G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 5 0 q11EdgeS000G010082P00LogH6 q11EdgeS000G010082P00LogH5 q11EdgeS000G010082P00LogH6_exact hBridge32
theorem q11EdgeS000G010082P00LogH4_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 4 2 = q11EdgeS000G010082P00LogH4 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH4 = N3.frac (1419777882028961115940060) (12719290004493454993359681) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (1 : Int) * (1413254444943717221484409 : Int) = (724826342804877161739 : Int) * 1413254444943717221484409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH5) = N3.frac (724826342804877161739) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12719290004493454993359681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1413254444943717221484409 + (724826342804877161739 : Int) * 9) * (12719290004493454993359681 : Int) = (1419777882028961115940060 : Int) * 9 * 1413254444943717221484409 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH5)) = N3.frac (1419777882028961115940060) (12719290004493454993359681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12719290004493454993359681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12719290004493454993359681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1419777882028961115940060 : Int) * 12719290004493454993359681 = (1419777882028961115940060 : Int) * 12719290004493454993359681 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH5)) = q11EdgeS000G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 4 1 q11EdgeS000G010082P00LogH5 q11EdgeS000G010082P00LogH4 q11EdgeS000G010082P00LogH5_exact hBridge32
theorem q11EdgeS000G010082P00LogH3_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 3 3 = q11EdgeS000G010082P00LogH3 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH3 = N3.frac (2006092583437243759909393785448622907347319085301) (13981016883072219758224641502374115502946010554967) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH4 = N3.frac (1419777882028961115940060) (12719290004493454993359681) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12719290004493454993359681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (1419777882028961115940060 : Int) * (1997288126153174251174948786053445071849430079281 : Int) = (1257779612009929819206428485025405071127000860 : Int) * 1413254444943717221484409 * 12719290004493454993359681 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH4) = N3.frac (1257779612009929819206428485025405071127000860) (1997288126153174251174948786053445071849430079281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13981016883072219758224641502374115502946010554967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1997288126153174251174948786053445071849430079281 + (1257779612009929819206428485025405071127000860 : Int) * 7) * (13981016883072219758224641502374115502946010554967 : Int) = (2006092583437243759909393785448622907347319085301 : Int) * 7 * 1997288126153174251174948786053445071849430079281 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH4)) = N3.frac (2006092583437243759909393785448622907347319085301) (13981016883072219758224641502374115502946010554967) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13981016883072219758224641502374115502946010554967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13981016883072219758224641502374115502946010554967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2006092583437243759909393785448622907347319085301 : Int) * 13981016883072219758224641502374115502946010554967 = (2006092583437243759909393785448622907347319085301 : Int) * 13981016883072219758224641502374115502946010554967 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH4)) = q11EdgeS000G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 3 2 q11EdgeS000G010082P00LogH4 q11EdgeS000G010082P00LogH3 q11EdgeS000G010082P00LogH4_exact hBridge32
theorem q11EdgeS000G010082P00LogH2_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 2 4 = q11EdgeS000G010082P00LogH2 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH2 = N3.frac (19838708036116913643394112075480723847130176480906540843444241011925423648) (98793671274174846763375538666911183791556750295873941669923495068140047515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH3 = N3.frac (2006092583437243759909393785448622907347319085301) (13981016883072219758224641502374115502946010554967) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13981016883072219758224641502374115502946010554967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19758734254834969352675107733382236758311350059174788333984699013628009503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (2006092583437243759909393785448622907347319085301 : Int) * (19758734254834969352675107733382236758311350059174788333984699013628009503 : Int) = (15994756256388858143800868419697417763765284346350501891908399659482829 : Int) * 1413254444943717221484409 * 13981016883072219758224641502374115502946010554967 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH3) = N3.frac (15994756256388858143800868419697417763765284346350501891908399659482829) (19758734254834969352675107733382236758311350059174788333984699013628009503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19758734254834969352675107733382236758311350059174788333984699013628009503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98793671274174846763375538666911183791556750295873941669923495068140047515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19758734254834969352675107733382236758311350059174788333984699013628009503 + (15994756256388858143800868419697417763765284346350501891908399659482829 : Int) * 5) * (98793671274174846763375538666911183791556750295873941669923495068140047515 : Int) = (19838708036116913643394112075480723847130176480906540843444241011925423648 : Int) * 5 * 19758734254834969352675107733382236758311350059174788333984699013628009503 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH3)) = N3.frac (19838708036116913643394112075480723847130176480906540843444241011925423648) (98793671274174846763375538666911183791556750295873941669923495068140047515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98793671274174846763375538666911183791556750295873941669923495068140047515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98793671274174846763375538666911183791556750295873941669923495068140047515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19838708036116913643394112075480723847130176480906540843444241011925423648 : Int) * 98793671274174846763375538666911183791556750295873941669923495068140047515 = (19838708036116913643394112075480723847130176480906540843444241011925423648 : Int) * 98793671274174846763375538666911183791556750295873941669923495068140047515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH3)) = q11EdgeS000G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 2 3 q11EdgeS000G010082P00LogH3 q11EdgeS000G010082P00LogH2 q11EdgeS000G010082P00LogH3_exact hBridge32
theorem q11EdgeS000G010082P00LogH1_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 1 5 = q11EdgeS000G010082P00LogH1 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH1 = N3.frac (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411) (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH2 = N3.frac (19838708036116913643394112075480723847130176480906540843444241011925423648) (98793671274174846763375538666911183791556750295873941669923495068140047515) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98793671274174846763375538666911183791556750295873941669923495068140047515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (19838708036116913643394112075480723847130176480906540843444241011925423648 : Int) * (139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635 : Int) = (158175800109715843588646907636839734186769770166086412308212627747753793554001050386711305442592 : Int) * 1413254444943717221484409 * 98793671274174846763375538666911183791556750295873941669923495068140047515 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH2) = N3.frac (158175800109715843588646907636839734186769770166086412308212627747753793554001050386711305442592) (139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635 + (158175800109715843588646907636839734186769770166086412308212627747753793554001050386711305442592 : Int) * 3) * (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 : Int) = (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411 : Int) * 3 * 139620595060536033576467855425791437522633795365530122211113458398191305223643208262126408091693635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH2)) = N3.frac (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411) (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411 : Int) * 418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 = (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411 : Int) * 418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH2)) = q11EdgeS000G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 1 4 q11EdgeS000G010082P00LogH2 q11EdgeS000G010082P00LogH1 q11EdgeS000G010082P00LogH2_exact hBridge32
theorem q11EdgeS000G010082P00LogH0_exact : hsum (q11EdgeS000G010082P00LogY ^ 2) 0 6 = q11EdgeS000G010082P00LogH0 := by
  have hBridge1 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt2 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge6 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge8 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P00LogH0 = N3.frac (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388) (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P00LogH1 = N3.frac (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411) (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905) := rfl
  have hInt19 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7973089770853648779129 : Int) * (140095122460865181107233796148701956725194104676028381448038096281434566604305211413286542008021411 : Int) * (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) = (372330329279737810361976120334912192152445101584435463588416729975817539320032497215808849707025021073219706541680643673 : Int) * 1413254444943717221484409 * 418861785181608100729403566277374312567901386096590366633340375194573915670929624786379224275080905 := rfl
  have hBridge23 : ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH1) = N3.frac (372330329279737810361976120334912192152445101584435463588416729975817539320032497215808849707025021073219706541680643673) (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 + (372330329279737810361976120334912192152445101584435463588416729975817539320032497215808849707025021073219706541680643673 : Int) * 1) * (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) = (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388 : Int) * 1 * 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH1)) = N3.frac (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388) (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388 : Int) * 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 = (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388 : Int) * 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P00LogY ^ 2) * q11EdgeS000G010082P00LogH1)) = q11EdgeS000G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 0 5 q11EdgeS000G010082P00LogH1 q11EdgeS000G010082P00LogH0 q11EdgeS000G010082P00LogH1_exact hBridge32
theorem q11EdgeS000G010082P00LogP0_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P00LogP0 := by
  have hBridge1 : q11EdgeS000G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P00LogP1_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P00LogP1 := by
  have hBridge1 : q11EdgeS000G010082P00LogP1 = N3.frac (7973089770853648779129) (1413254444943717221484409) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7973089770853648779129 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP0 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7973089770853648779129 : Int) * 1413254444943717221484409 = (7973089770853648779129 : Int) * 1413254444943717221484409 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP0 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 0 q11EdgeS000G010082P00LogP0 q11EdgeS000G010082P00LogP1 q11EdgeS000G010082P00LogP0_exact hBridge19
theorem q11EdgeS000G010082P00LogP2_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P00LogP2 := by
  have hBridge1 : q11EdgeS000G010082P00LogP2 = N3.frac (63570160494091089596821555058768432225998641) (1997288126153174251174948786053445071849430079281) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP1 = N3.frac (7973089770853648779129) (1413254444943717221484409) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7973089770853648779129 : Int) * (7973089770853648779129 : Int) * (1997288126153174251174948786053445071849430079281 : Int) = (63570160494091089596821555058768432225998641 : Int) * 1413254444943717221484409 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP1 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (63570160494091089596821555058768432225998641) (1997288126153174251174948786053445071849430079281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63570160494091089596821555058768432225998641 : Int) * 1997288126153174251174948786053445071849430079281 = (63570160494091089596821555058768432225998641 : Int) * 1997288126153174251174948786053445071849430079281 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP1 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 1 q11EdgeS000G010082P00LogP1 q11EdgeS000G010082P00LogP2 q11EdgeS000G010082P00LogP1_exact hBridge19
theorem q11EdgeS000G010082P00LogP3_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P00LogP3 := by
  have hBridge1 : q11EdgeS000G010082P00LogP3 = N3.frac (506850596366962401807386811207402409094837018607051689702463163689) (2822676322119281336096443961911748108330192865596398333426385573375429929) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP2 = N3.frac (63570160494091089596821555058768432225998641) (1997288126153174251174948786053445071849430079281) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (1997288126153174251174948786053445071849430079281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2822676322119281336096443961911748108330192865596398333426385573375429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63570160494091089596821555058768432225998641 : Int) * (7973089770853648779129 : Int) * (2822676322119281336096443961911748108330192865596398333426385573375429929 : Int) = (506850596366962401807386811207402409094837018607051689702463163689 : Int) * 1997288126153174251174948786053445071849430079281 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP2 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (506850596366962401807386811207402409094837018607051689702463163689) (2822676322119281336096443961911748108330192865596398333426385573375429929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2822676322119281336096443961911748108330192865596398333426385573375429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2822676322119281336096443961911748108330192865596398333426385573375429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506850596366962401807386811207402409094837018607051689702463163689 : Int) * 2822676322119281336096443961911748108330192865596398333426385573375429929 = (506850596366962401807386811207402409094837018607051689702463163689 : Int) * 2822676322119281336096443961911748108330192865596398333426385573375429929 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP2 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 2 q11EdgeS000G010082P00LogP2 q11EdgeS000G010082P00LogP3 q11EdgeS000G010082P00LogP2_exact hBridge19
theorem q11EdgeS000G010082P00LogP4_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P00LogP4 := by
  have hBridge1 : q11EdgeS000G010082P00LogP4 = N3.frac (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881) (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP3 = N3.frac (506850596366962401807386811207402409094837018607051689702463163689) (2822676322119281336096443961911748108330192865596398333426385573375429929) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (2822676322119281336096443961911748108330192865596398333426385573375429929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (506850596366962401807386811207402409094837018607051689702463163689 : Int) * (7973089770853648779129 : Int) * (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 : Int) = (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881 : Int) * 2822676322119281336096443961911748108330192865596398333426385573375429929 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP3 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881) (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881 : Int) * 3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 = (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881 : Int) * 3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP3 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 3 q11EdgeS000G010082P00LogP3 q11EdgeS000G010082P00LogP4 q11EdgeS000G010082P00LogP3_exact hBridge19
theorem q11EdgeS000G010082P00LogP5_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P00LogP5 := by
  have hBridge1 : q11EdgeS000G010082P00LogP5 = N3.frac (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649) (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP4 = N3.frac (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881) (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4041165305244499484614568312043782790628455473804404503939067325315305582477209733846881 : Int) * (7973089770853648779129 : Int) * (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 : Int) = (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649 : Int) * 3989159858872458102184795869308326786360965581872289206031813097091180149246948807489325945476961 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP4 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649) (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649 : Int) * 5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 = (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649 : Int) * 5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP4 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 4 q11EdgeS000G010082P00LogP4 q11EdgeS000G010082P00LogP5 q11EdgeS000G010082P00LogP4_exact hBridge19
theorem q11EdgeS000G010082P00LogP6_exact : (q11EdgeS000G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P00LogP6 := by
  have hBridge1 : q11EdgeS000G010082P00LogP6 = N3.frac (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721) (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041) := rfl
  have hBridge2 : q11EdgeS000G010082P00LogP5 = N3.frac (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649) (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049) := rfl
  have hBridge3 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hInt4 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge8 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge10 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge9.trans hBridge8
  have hInt11 : (5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32220573757573582018631126607606348318765335695105242169158569540543178657735278272538217952272234994274546649 : Int) * (7973089770853648779129 : Int) * (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 : Int) = (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721 : Int) * 5637697902142553100188722163242154180086041325952266972933185187815326654710789920231327631259472726180496046367930201049 * 1413254444943717221484409 := rfl
  have hBridge15 : (q11EdgeS000G010082P00LogP5 * (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721) (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721 : Int) * 7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 = (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721 : Int) * 7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 := rfl
  have hBridge19 : (q11EdgeS000G010082P00LogP5 * (q11EdgeS000G010082P00LogY ^ 2)) = q11EdgeS000G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00LogY ^ 2) 5 q11EdgeS000G010082P00LogP5 q11EdgeS000G010082P00LogP6 q11EdgeS000G010082P00LogP5_exact hBridge19
def q11EdgeS000G010082P00LogPositive : QI := ⟨((844864560901 : Rat) / 549755813888), ((422432280451 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P00LogPositive_exact : logPos q11EdgeS000G010082P00LogArgument q11EdgeS000G010082P00LogK = q11EdgeS000G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P00LogArgument q11EdgeS000G010082P00LogK q11EdgeS000G010082P00LogDown q11EdgeS000G010082P00LogUp q11EdgeS000G010082P00LogY q11EdgeS000G010082P00LogH0 q11EdgeS000G010082P00LogP6 q11EdgeS000G010082P00LogPositive
    q11EdgeS000G010082P00LogDown_exact q11EdgeS000G010082P00LogUp_exact q11EdgeS000G010082P00LogY_exact q11EdgeS000G010082P00LogH0_exact q11EdgeS000G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00LogDown = N3.frac (639047973515) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082P00LogUp = N3.frac (1278095947031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P00LogY = N3.frac (89292159627) (1188803787403) := rfl
  have hBridge7 : q11EdgeS000G010082P00LogH0 = N3.frac (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388) (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715) := rfl
  have hBridge8 : q11EdgeS000G010082P00LogP6 = N3.frac (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721) (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639047973515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639047973514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188803787403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188803787402 rfl
  have hInt15 : (0 : Int) * 1188803787403 ≤ (89292159627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89292159627 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89292159627 : Int) * (197691756904269096316967251833810308495163891509913779516249898303512250454197679705312275943788570437390581329419237680388 : Int) * (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) = (17652323914438075506097677639276098541788288358229731253571868759739732362306222468459762063455441110633612997412828442161858503295276 : Int) * 1188803787403 * 197319426574989358506605275713475396303011446408329344052661481573536432914877647208096467094081545416317361622877557036715 := rfl
  have hBridge21 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0) = N3.frac (17652323914438075506097677639276098541788288358229731253571868759739732362306222468459762063455441110633612997412828442161858503295276) (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17652323914438075506097677639276098541788288358229731253571868759739732362306222468459762063455441110633612997412828442161858503295276 : Int) * (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) = (35304647828876151012195355278552197083576576716459462507143737519479464724612444936919524126910882221267225994825656884323717006590552 : Int) * 1 * 234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) = N3.frac (35304647828876151012195355278552197083576576716459462507143737519479464724612444936919524126910882221267225994825656884323717006590552) (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9471796101345063760299602503555010551863346929530490701389479337776906883421373621516974691470291874002035323238135508554201508727517117997857085108015118523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89292159627 : Int) * (256897527037545440265992369266268788527785583748603395949063234870408518584764209491562386738717434970836900252836337781958808088721 : Int) * (9471796101345063760299602503555010551863346929530490701389479337776906883421373621516974691470291874002035323238135508554201508727517117997857085108015118523 : Int) = (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 1188803787403 * 7967501619452832890126140596517275303285087013527994956612379440764784482296711824952657074614762371153420701261029012810510853936976265588945041 := rfl
  have hBridge31 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) = N3.frac (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067) (9471796101345063760299602503555010551863346929530490701389479337776906883421373621516974691470291874002035323238135508554201508727517117997857085108015118523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188803787403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89292159627 : Int) * (89292159627 : Int) * (1413254444943717221484409 : Int) = (7973089770853648779129 : Int) * 1188803787403 * 1188803787403 := rfl
  have hBridge36 : (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) = N3.frac (7973089770853648779129) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082P00LogY ^ 2) = (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogY) := pow_two q11EdgeS000G010082P00LogY
  have hBridge38 : (q11EdgeS000G010082P00LogY ^ 2) = N3.frac (7973089770853648779129) (1413254444943717221484409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1413254444943717221484409 - (7973089770853648779129 : Int) * 1) * (1413254444943717221484409 : Int) = (1405281355172863572705280 : Int) * 1 * 1413254444943717221484409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2)) = N3.frac (1405281355172863572705280) (1413254444943717221484409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9471796101345063760299602503555010551863346929530490701389479337776906883421373621516974691470291874002035323238135508554201508727517117997857085108015118523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1413254444943717221484409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9418359523892619690796816215119585717850393585526795490839296852427394862080968964307252683439951462084953675981167105721936633763648866315594217000439644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1405281355172863572705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 1413254444943717221484409 * (9418359523892619690796816215119585717850393585526795490839296852427394862080968964307252683439951462084953675981167105721936633763648866315594217000439644160 : Int) = (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 9471796101345063760299602503555010551863346929530490701389479337776906883421373621516974691470291874002035323238135508554201508727517117997857085108015118523 * (1405281355172863572705280 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))) = N3.frac (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067) (9418359523892619690796816215119585717850393585526795490839296852427394862080968964307252683439951462084953675981167105721936633763648866315594217000439644160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9418359523892619690796816215119585717850393585526795490839296852427394862080968964307252683439951462084953675981167105721936633763648866315594217000439644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) = (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 1 * 9418359523892619690796816215119585717850393585526795490839296852427394862080968964307252683439951462084953675981167105721936633763648866315594217000439644160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2)))) = N3.frac (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067) (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G010082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G010082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G010082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278095947031 : Int) * 549755813888 - (639047973515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278095947030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639047973515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1278095947030 : Int) = (1 : Int) * 1099511627776 * (639047973515 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) / q11EdgeS000G010082P00LogDown) = N3.frac (1) (1278095947030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((35304647828876151012195355278552197083576576716459462507143737519479464724612444936919524126910882221267225994825656884323717006590552 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 - (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145) * (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) = (708756619212316677899347247956689937544256311277609909355541812470072213174243027654187526058710284576802491131527852613408227711915019503132853131117283141 : Int) * 234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) = N3.frac (708756619212316677899347247956689937544256311277609909355541812470072213174243027654187526058710284576802491131527852613408227711915019503132853131117283141) (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((708756619212316677899347247956689937544256311277609909355541812470072213174243027654187526058710284576802491131527852613408227711915019503132853131117283141 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080) * (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Int) = (690180394048537719458983812092879701947608141461771937811903935716198690569622745562214334903597256922135565323365067967483200609410588956569456898241687189219902703686197 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogK : Rat) * L2.lo)) = N3.frac (690180394048537719458983812092879701947608141461771937811903935716198690569622745562214334903597256922135565323365067967483200609410588956569456898241687189219902703686197) (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((35304647828876151012195355278552197083576576716459462507143737519479464724612444936919524126910882221267225994825656884323717006590552 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 + (22938934992018055874496983976087601531910936668909671469398039529165510100171361924077057146302665144663960587158138932732757012596734310267067 : Int) * 234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145) * (941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416 : Int) = (141751323842472511153866256813687786302441697296134746245775926362602201850660271734877573756511687738219019292363436106916508797956097003431609319947563455 : Int) * 234574081640535517787073727760520604168876391704683085455586622376873407505813178107330748967627902716645433893901202376574945525501145 * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) = N3.frac (141751323842472511153866256813687786302441697296134746245775926362602201850660271734877573756511687738219019292363436106916508797956097003431609319947563455) (941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278095947030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((141751323842472511153866256813687786302441697296134746245775926362602201850660271734877573756511687738219019292363436106916508797956097003431609319947563455 : Int) * 1278095947030 + (1 : Int) * 941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416) * (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) = (708756619216047083345597648692244766309089833460658134843738967281175097220766585909019360548891910671606721988180834727595702748408935275535222194839271611 : Int) * 941835952389261969079681621511958571785039358552679549083929685242739486208096896430725268343995146208495367598116710572193663376364886631559421700043964416 * 1278095947030 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) / q11EdgeS000G010082P00LogDown)) = N3.frac (708756619216047083345597648692244766309089833460658134843738967281175097220766585909019360548891910671606721988180834727595702748408935275535222194839271611) (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((708756619216047083345597648692244766309089833460658134843738967281175097220766585909019360548891910671606721988180834727595702748408935275535222194839271611 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080) * (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Int) = (690180394048893478646269117140815898127535045987354042609843956124507642857045198022241956111050278454109545610925810686777980264149499906097608000067938918833740347977163 : Int) * 4709179761946309845398408107559792858925196792763397745419648426213697431040484482153626341719975731042476837990583552860968316881824433157797108500219822080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) / q11EdgeS000G010082P00LogDown)) + ((q11EdgeS000G010082P00LogK : Rat) * L2.hi)) = N3.frac (690180394048893478646269117140815898127535045987354042609843956124507642857045198022241956111050278454109545610925810686777980264149499906097608000067938918833740347977163) (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689729121802 : Int) * 449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 ≤ (690180394048537719458983812092879701947608141461771937811903935716198690569622745562214334903597256922135565323365067967483200609410588956569456898241687189219902703686197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436483581792204843346006002763767710519662868875831998907886574454796027877024811026934470678768165513876026669125092153448437146116442451492570528165341346353858973007872 rfl
  have hInt114 : (690180394048537719458983812092879701947608141461771937811903935716198690569622745562214334903597256922135565323365067967483200609410588956569456898241687189219902703686197 : Int) * 1099511627776 < ((1689729121802 : Int)+1) * 449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12618797238624571536502094652136607233670870668406830268028993535859626175755767791732592244660916502351393946126787811472399958854912334216534820442658653646141026992127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogK : Rat) * L2.lo))) = N3.frac (1689729121802) 1099511627776 := root129_rdn_cert (1689729121802 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689729121804 : Int)-1) * 449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 < (690180394048893478646269117140815898127535045987354042609843956124507642857045198022241956111050278454109545610925810686777980264149499906097608000067938918833740347977163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378542565869708024244534676528967164386050209650844580486407291521119689519189599936077695425627379951297397821217033149754850442352284770453430736003393514899159004479487 rfl
  have hInt118 : (690180394048893478646269117140815898127535045987354042609843956124507642857045198022241956111050278454109545610925810686777980264149499906097608000067938918833740347977163 : Int) * 1099511627776 ≤ (1689729121804 : Int) * 449102379030829414882508097415904317753333739544238829175915567990655654052780578818667062923429082016227420615251879964920837104971354785709105348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70559813161121390637973420886937153367283529893394248689508276469535964533590978882589367497801702064930022794034846815165986662619070015255674612604606485100840995520512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) / q11EdgeS000G010082P00LogDown)) + ((q11EdgeS000G010082P00LogK : Rat) * L2.hi))) = N3.frac (1689729121804) 1099511627776 := root129_rup_cert (1689729121804 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082P00LogPositive.lo = N3.frac (844864560901) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G010082P00LogPositive.hi = N3.frac (422432280451) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689729121802 : Int) * 549755813888 = (844864560901 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogK : Rat) * L2.lo))) = q11EdgeS000G010082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689729121804 : Int) * 274877906944 = (422432280451 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P00LogY * q11EdgeS000G010082P00LogP6) / ((1 : Rat) - (q11EdgeS000G010082P00LogY ^ 2))))) + ((q11EdgeS000G010082P00LogUp - q11EdgeS000G010082P00LogDown) / q11EdgeS000G010082P00LogDown)) + ((q11EdgeS000G010082P00LogK : Rat) * L2.hi))) = q11EdgeS000G010082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082P00LogValue : QI := ⟨((844864560901 : Rat) / 549755813888), ((422432280451 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P00LogValue_exact : logI q11EdgeS000G010082P00LogArgument = q11EdgeS000G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P00LogArgument q11EdgeS000G010082P00LogK q11EdgeS000G010082P00LogPositive q11EdgeS000G010082P00LogValue q11EdgeS000G010082P00LogK_exact q11EdgeS000G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00LogArgument = N3.frac (116257228647621135055130932254962684512500241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (116257228647621135055130932254962684512500241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116257228647621135055130932254962684512500240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P00LogPositive.lo = N3.frac (844864560901) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082P00LogPositive.hi = N3.frac (422432280451) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G010082P00LogValue.lo = N3.frac (844864560901) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082P00LogValue.hi = N3.frac (422432280451) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844864560901 : Int) * 549755813888 = (844864560901 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082P00LogPositive.lo = q11EdgeS000G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422432280451 : Int) * 274877906944 = (422432280451 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G010082P00LogPositive.hi = q11EdgeS000G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P00AtanMagnitude : Rat := ((10781870215063829275671 : Rat) / 92213410850000000000)
def q11EdgeS000G010082P00AtanReduced : Rat := ((92213410850000000000 : Rat) / 10781870215063829275671)
def q11EdgeS000G010082P00AtanRatio : Rat := ((92213410850000000000 : Rat) / 10781870215063829275671)
def q11EdgeS000G010082P00AtanDown : Rat := ((9403722679 : Rat) / 1099511627776)
def q11EdgeS000G010082P00AtanUp : Rat := ((1175465335 : Rat) / 137438953472)
def q11EdgeS000G010082P00AtanIndex : Nat := 0
theorem q11EdgeS000G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P00AtanArgument = q11EdgeS000G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P00AtanArgument = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (10781870215063829275671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781870215063829275671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P00AtanMagnitude = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781870215063829275671 : Int) * 92213410850000000000 = (10781870215063829275671 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P00AtanArgument = q11EdgeS000G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P00AtanMagnitude = q11EdgeS000G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P00AtanMagnitude = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (10781870215063829275671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10689656804213829275670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (10781870215063829275671 : Int) = (92213410850000000000 : Int) * 1 * (10781870215063829275671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P00AtanMagnitude) = N3.frac (92213410850000000000) (10781870215063829275671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P00AtanReduced = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hInt14 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 10781870215063829275671 = (92213410850000000000 : Int) * 10781870215063829275671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P00AtanMagnitude) = q11EdgeS000G010082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P00AtanIndex_exact : atIdx q11EdgeS000G010082P00AtanReduced = q11EdgeS000G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P00AtanReduced = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781870215063829275671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781870215063829275670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 10781870215063829275671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10044162928263829275670 rfl
  have hBridge13 : q11EdgeS000G010082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P00AtanIndex]
theorem q11EdgeS000G010082P00AtanRatio_exact : (q11EdgeS000G010082P00AtanReduced - (q11EdgeS000G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P00AtanReduced * ((q11EdgeS000G010082P00AtanIndex : Rat) / 4)) = q11EdgeS000G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P00AtanReduced = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 10781870215063829275671) * (10781870215063829275671 : Int) = (92213410850000000000 : Int) * 10781870215063829275671 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P00AtanReduced - ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (10781870215063829275671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781870215063829275671 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P00AtanReduced * ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P00AtanReduced * ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (10781870215063829275671 : Int) = (92213410850000000000 : Int) * 10781870215063829275671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P00AtanReduced - ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P00AtanReduced * ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (10781870215063829275671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P00AtanRatio = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hInt35 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781870215063829275671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 10781870215063829275671 = (92213410850000000000 : Int) * 10781870215063829275671 := rfl
  have hBridge38 : ((q11EdgeS000G010082P00AtanReduced - ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P00AtanReduced * ((q11EdgeS000G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P00AtanDown_exact : rdn q11EdgeS000G010082P00AtanRatio = q11EdgeS000G010082P00AtanDown := by
  have hBridge1 : q11EdgeS000G010082P00AtanRatio = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hInt2 : 0 < (10781870215063829275671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9403722679 : Int) * 10781870215063829275671 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3030220977388474357391 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((9403722679 : Int)+1) * 10781870215063829275671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7751649237675354918279 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P00AtanRatio) = N3.frac (9403722679) 1099511627776 := root129_rdn_cert (9403722679 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9403722679 : Int) * 1099511627776 = (9403722679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P00AtanRatio) = q11EdgeS000G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P00AtanUp_exact : rup q11EdgeS000G010082P00AtanRatio = q11EdgeS000G010082P00AtanUp := by
  have hBridge1 : q11EdgeS000G010082P00AtanRatio = N3.frac (92213410850000000000) (10781870215063829275671) := rfl
  have hInt2 : 0 < (10781870215063829275671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9403722680 : Int)-1) * 10781870215063829275671 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3030220977388474357390 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (9403722680 : Int) * 10781870215063829275671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7751649237675354918280 rfl
  have hBridge5 : (rup q11EdgeS000G010082P00AtanRatio) = N3.frac (9403722680) 1099511627776 := root129_rup_cert (9403722680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P00AtanUp = N3.frac (1175465335) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9403722680 : Int) * 137438953472 = (1175465335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P00AtanRatio) = q11EdgeS000G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P00AtanH0 : Rat := ((8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G010082P00AtanH1 : Rat := ((2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G010082P00AtanH2 : Rat := ((1224361045438745259833127718260560778002770721191873562916229399878877346293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082P00AtanH3 : Rat := ((144680430879502475291779879845050915635084101780895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082P00AtanH4 : Rat := ((13297388145758909071334567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P00AtanP1 : Rat := ((88430000223538937041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P00AtanP2 : Rat := ((7819864939535096455040916373420161835681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P00AtanP3 : Rat := ((691510658351132875907127433174798603406186432426326046359921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P00AtanP4 : Rat := ((61150287672570237736801631734076065546834305974130249347664712978188827644733761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P00AtanP5 : Rat := ((5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P00AtanP6 : Rat := ((478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P00AtanH6_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 6 0 = q11EdgeS000G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P00AtanH5_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 5 1 = q11EdgeS000G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88430000223538937041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH6)) = q11EdgeS000G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 5 0 q11EdgeS000G010082P00AtanH6 q11EdgeS000G010082P00AtanH5 q11EdgeS000G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e07f97cdd3c0ad7b : q11EdgeS000G010082P00AtanH4 = N3.frac (13297388145758909071334567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanH4_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 4 2 = q11EdgeS000G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH4 = N3.frac (13297388145758909071334567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e07f97cdd3c0ad7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88430000223538937041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-88430000223538937041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH5) = N3.frac (-88430000223538937041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-88430000223538937041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297388145758909071334567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH5)) = N3.frac (13297388145758909071334567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297388145758909071334567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297388145758909071334567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH5)) = q11EdgeS000G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 4 1 q11EdgeS000G010082P00AtanH5 q11EdgeS000G010082P00AtanH4 q11EdgeS000G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_48bff0f4fc8279ef : q11EdgeS000G010082P00AtanH3 = N3.frac (144680430879502475291779879845050915635084101780895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanH3_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 3 3 = q11EdgeS000G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH3 = N3.frac (144680430879502475291779879845050915635084101780895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48bff0f4fc8279ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH4 = N3.frac (13297388145758909071334567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e07f97cdd3c0ad7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-88430000223538937041 : Int) * (13297388145758909071334567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1175888036701944340702656265871901550459996247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH4) = N3.frac (-1175888036701944340702656265871901550459996247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1175888036701944340702656265871901550459996247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144680430879502475291779879845050915635084101780895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH4)) = N3.frac (144680430879502475291779879845050915635084101780895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144680430879502475291779879845050915635084101780895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144680430879502475291779879845050915635084101780895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH4)) = q11EdgeS000G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 3 2 q11EdgeS000G010082P00AtanH4 q11EdgeS000G010082P00AtanH3 q11EdgeS000G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_774abe31dabe73dd : q11EdgeS000G010082P00AtanH2 = N3.frac (1224361045438745259833127718260560778002770721191873562916229399878877346293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanH2_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 2 4 = q11EdgeS000G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH2 = N3.frac (1224361045438745259833127718260560778002770721191873562916229399878877346293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_774abe31dabe73dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH3 = N3.frac (144680430879502475291779879845050915635084101780895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48bff0f4fc8279ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-88430000223538937041 : Int) * (144680430879502475291779879845050915635084101780895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-12794090535016113619489950856350693135123868586075012408739523381631695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH3) = N3.frac (-12794090535016113619489950856350693135123868586075012408739523381631695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-12794090535016113619489950856350693135123868586075012408739523381631695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224361045438745259833127718260560778002770721191873562916229399878877346293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH3)) = N3.frac (1224361045438745259833127718260560778002770721191873562916229399878877346293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224361045438745259833127718260560778002770721191873562916229399878877346293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224361045438745259833127718260560778002770721191873562916229399878877346293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH3)) = q11EdgeS000G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 2 3 q11EdgeS000G010082P00AtanH3 q11EdgeS000G010082P00AtanH2 q11EdgeS000G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09fd829447cb2850 : q11EdgeS000G010082P00AtanH1 = N3.frac (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanH1_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 1 5 = q11EdgeS000G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH1 = N3.frac (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09fd829447cb2850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH2 = N3.frac (1224361045438745259833127718260560778002770721191873562916229399878877346293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_774abe31dabe73dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88430000223538937041 : Int) * (1224361045438745259833127718260560778002770721191873562916229399878877346293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-108270247521840609978828100985656112777144496662312721136750554692852479909327566138752081739013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH2) = N3.frac (-108270247521840609978828100985656112777144496662312721136750554692852479909327566138752081739013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-108270247521840609978828100985656112777144496662312721136750554692852479909327566138752081739013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH2)) = N3.frac (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH2)) = q11EdgeS000G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 1 4 q11EdgeS000G010082P00AtanH2 q11EdgeS000G010082P00AtanH1 q11EdgeS000G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c16431bf9e5cba4 : q11EdgeS000G010082P00AtanH0 = N3.frac (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanH0_exact : hsum (-q11EdgeS000G010082P00AtanDown ^ 2) 0 6 = q11EdgeS000G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge8 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (-88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P00AtanH0 = N3.frac (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c16431bf9e5cba4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P00AtanH1 = N3.frac (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09fd829447cb2850
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-88430000223538937041 : Int) * (2466956756241129304556271242524847036253346578825271636567696306479970930796730507710382458330006267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-218152986505863955418166453402416655140364061480711056231256524488453127398989341023709629721837603605472076920048435947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH1) = N3.frac (-218152986505863955418166453402416655140364061480711056231256524488453127398989341023709629721837603605472076920048435947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-218152986505863955418166453402416655140364061480711056231256524488453127398989341023709629721837603605472076920048435947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH1)) = N3.frac (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P00AtanDown ^ 2)) * q11EdgeS000G010082P00AtanH1)) = q11EdgeS000G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P00AtanDown ^ 2) 0 5 q11EdgeS000G010082P00AtanH1 q11EdgeS000G010082P00AtanH0 q11EdgeS000G010082P00AtanH1_exact hBridge33
theorem q11EdgeS000G010082P00AtanP0_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab5c4c58155ca1ff : q11EdgeS000G010082P00AtanP1 = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP1_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP1 = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab5c4c58155ca1ff
  have hBridge2 : q11EdgeS000G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP0 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88430000223538937041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (88430000223538937041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP0 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 0 q11EdgeS000G010082P00AtanP0 q11EdgeS000G010082P00AtanP1 q11EdgeS000G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7388c807f2be217 : q11EdgeS000G010082P00AtanP2 = N3.frac (7819864939535096455040916373420161835681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP2_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP2 = N3.frac (7819864939535096455040916373420161835681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7388c807f2be217
  have hBridge2 : q11EdgeS000G010082P00AtanP1 = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab5c4c58155ca1ff
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88430000223538937041 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7819864939535096455040916373420161835681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP1 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (7819864939535096455040916373420161835681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7819864939535096455040916373420161835681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7819864939535096455040916373420161835681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP1 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 1 q11EdgeS000G010082P00AtanP1 q11EdgeS000G010082P00AtanP2 q11EdgeS000G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f6bb156f8bbc766 : q11EdgeS000G010082P00AtanP3 = N3.frac (691510658351132875907127433174798603406186432426326046359921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP3_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP3 = N3.frac (691510658351132875907127433174798603406186432426326046359921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f6bb156f8bbc766
  have hBridge2 : q11EdgeS000G010082P00AtanP2 = N3.frac (7819864939535096455040916373420161835681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7388c807f2be217
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7819864939535096455040916373420161835681 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (691510658351132875907127433174798603406186432426326046359921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP2 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (691510658351132875907127433174798603406186432426326046359921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691510658351132875907127433174798603406186432426326046359921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (691510658351132875907127433174798603406186432426326046359921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP2 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 2 q11EdgeS000G010082P00AtanP2 q11EdgeS000G010082P00AtanP3 q11EdgeS000G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_850be9a7d23cb171 : q11EdgeS000G010082P00AtanP4 = N3.frac (61150287672570237736801631734076065546834305974130249347664712978188827644733761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP4_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP4 = N3.frac (61150287672570237736801631734076065546834305974130249347664712978188827644733761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_850be9a7d23cb171
  have hBridge2 : q11EdgeS000G010082P00AtanP3 = N3.frac (691510658351132875907127433174798603406186432426326046359921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f6bb156f8bbc766
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691510658351132875907127433174798603406186432426326046359921 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61150287672570237736801631734076065546834305974130249347664712978188827644733761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP3 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (61150287672570237736801631734076065546834305974130249347664712978188827644733761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61150287672570237736801631734076065546834305974130249347664712978188827644733761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61150287672570237736801631734076065546834305974130249347664712978188827644733761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP3 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 3 q11EdgeS000G010082P00AtanP3 q11EdgeS000G010082P00AtanP4 q11EdgeS000G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d4c86b866f78c84 : q11EdgeS000G010082P00AtanP5 = N3.frac (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP5_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP5 = N3.frac (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d4c86b866f78c84
  have hBridge2 : q11EdgeS000G010082P00AtanP4 = N3.frac (61150287672570237736801631734076065546834305974130249347664712978188827644733761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_850be9a7d23cb171
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61150287672570237736801631734076065546834305974130249347664712978188827644733761 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP4 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP4 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 4 q11EdgeS000G010082P00AtanP4 q11EdgeS000G010082P00AtanP5 q11EdgeS000G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e328c33a5391f17 : q11EdgeS000G010082P00AtanP6 = N3.frac (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanP6_exact : (q11EdgeS000G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P00AtanP6 = N3.frac (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e328c33a5391f17
  have hBridge2 : q11EdgeS000G010082P00AtanP5 = N3.frac (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d4c86b866f78c84
  have hBridge3 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9403722679 : Int) * (9403722679 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (88430000223538937041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P00AtanDown ^ 2) = (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanDown) := pow_two q11EdgeS000G010082P00AtanDown
  have hBridge10 : (q11EdgeS000G010082P00AtanDown ^ 2) = N3.frac (88430000223538937041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5407519952554856429143085090341648761216254947871121109824022552322491623432494434315740515386141201 : Int) * (88430000223538937041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P00AtanP5 * (q11EdgeS000G010082P00AtanDown ^ 2)) = N3.frac (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P00AtanP5 * (q11EdgeS000G010082P00AtanDown ^ 2)) = q11EdgeS000G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P00AtanDown ^ 2) 5 q11EdgeS000G010082P00AtanP5 q11EdgeS000G010082P00AtanP6 q11EdgeS000G010082P00AtanP5_exact hBridge19
def q11EdgeS000G010082P00AtanSeries : QI := ⟨((101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Rat) / (3465 * 2 ^ 520)), ((101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G010082P00AtanShifted : QI := ⟨((101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Rat) / (3465 * 2 ^ 520)), ((101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G010082P00AtanPositive : QI := ⟨((354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Rat) / (66089630126953125 * 2 ^ 520)), ((354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G010082P00AtanValue : QI := ⟨((1717705332775 : Rat) / 1099511627776), ((1717705332777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2673c54a739c013c : q11EdgeS000G010082P00AtanSeries.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f8069713ee88a1d : q11EdgeS000G010082P00AtanSeries.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanSeries_exact : atser q11EdgeS000G010082P00AtanRatio = q11EdgeS000G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P00AtanRatio q11EdgeS000G010082P00AtanDown q11EdgeS000G010082P00AtanUp q11EdgeS000G010082P00AtanH0 q11EdgeS000G010082P00AtanP6 q11EdgeS000G010082P00AtanSeries
    q11EdgeS000G010082P00AtanDown_exact q11EdgeS000G010082P00AtanUp_exact q11EdgeS000G010082P00AtanH0_exact q11EdgeS000G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00AtanDown = N3.frac (9403722679) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P00AtanUp = N3.frac (1175465335) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G010082P00AtanH0 = N3.frac (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c16431bf9e5cba4
  have hBridge7 : q11EdgeS000G010082P00AtanP6 = N3.frac (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e328c33a5391f17
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9403722679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9403722679 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9403722679 : Int) * (8947277674584632399202341764537033727897290208091778760902003413888855557160955750050697439485955748321799018808650016111893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (84137717983801889597257242761085782002415662912477289247344687999722054588229660440067198911461312172484117623250849717885123605721347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) = N3.frac (84137717983801889597257242761085782002415662912477289247344687999722054588229660440067198911461312172484117623250849717885123605721347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9403722679 : Int) * (478186990613217216251234372951922175544741044653899297119705593052916158173117066165267187441685695388625509734275126241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4496737848432270853614980034672334738813100540794024526106734863194852523698092163220266612639923763715903424526138268258079719639 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) = N3.frac (4496737848432270853614980034672334738813100540794024526106734863194852523698092163220266612639923763715903424526138268258079719639) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4496737848432270853614980034672334738813100540794024526106734863194852523698092163220266612639923763715903424526138268258079719639 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (345902911417866988739613848820948826062546195445694194315902681784219424899853243324635893279994135670454109578933712942929209203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat)) = N3.frac (345902911417866988739613848820948826062546195445694194315902681784219424899853243324635893279994135670454109578933712942929209203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((84137717983801889597257242761085782002415662912477289247344687999722054588229660440067198911461312172484117623250849717885123605721347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (345902911417866988739613848820948826062546195445694194315902681784219424899853243324635893279994135670454109578933712942929209203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) - ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat))) = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((84137717983801889597257242761085782002415662912477289247344687999722054588229660440067198911461312172484117623250849717885123605721347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (345902911417866988739613848820948826062546195445694194315902681784219424899853243324635893279994135670454109578933712942929209203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (101716259674072224281156931474911733371431295446997836478729986578822133324858394346241159180871230245296578974074399480433529304705060797813166575420965827467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) + ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat))) = N3.frac (101716259674072224281156931474911733371431295446997836478729986578822133324858394346241159180871230245296578974074399480433529304705060797813166575420965827467) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1175465335 : Int) * 1099511627776 - (9403722679 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P00AtanUp - q11EdgeS000G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((101716259674072224281156931474911733371431295446997836478729986578822133324858394346241159180871230245296578974074399480433529304705060797813166575420965827467 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) + ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P00AtanUp - q11EdgeS000G010082P00AtanDown)) = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P00AtanSeries.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2673c54a739c013c
  have hBridge52 : q11EdgeS000G010082P00AtanSeries.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f8069713ee88a1d
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) - ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat))) = q11EdgeS000G010082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanH0) + ((q11EdgeS000G010082P00AtanDown * q11EdgeS000G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P00AtanUp - q11EdgeS000G010082P00AtanDown)) = q11EdgeS000G010082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00fa40e401fe5937 : q11EdgeS000G010082P00AtanShifted.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f05432e4e5edc9a0 : q11EdgeS000G010082P00AtanShifted.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanShifted_exact : atanS q11EdgeS000G010082P00AtanReduced = q11EdgeS000G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P00AtanReduced q11EdgeS000G010082P00AtanRatio q11EdgeS000G010082P00AtanIndex q11EdgeS000G010082P00AtanSeries q11EdgeS000G010082P00AtanShifted
    q11EdgeS000G010082P00AtanIndex_exact q11EdgeS000G010082P00AtanRatio_exact q11EdgeS000G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00AtanSeries.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2673c54a739c013c
  have hBridge5 : q11EdgeS000G010082P00AtanSeries.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f8069713ee88a1d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P00AtanSeries.lo) = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P00AtanSeries.hi) = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P00AtanShifted.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fa40e401fe5937
  have hBridge17 : q11EdgeS000G010082P00AtanShifted.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05432e4e5edc9a0
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P00AtanSeries.lo) = q11EdgeS000G010082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P00AtanSeries.hi) = q11EdgeS000G010082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_787c644d51318055 : q11EdgeS000G010082P00AtanPositive.lo = N3.frac (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7e5e75b7362ba42 : q11EdgeS000G010082P00AtanPositive.hi = N3.frac (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P00AtanPositive_exact : atanP q11EdgeS000G010082P00AtanMagnitude = q11EdgeS000G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P00AtanMagnitude q11EdgeS000G010082P00AtanReduced q11EdgeS000G010082P00AtanShifted q11EdgeS000G010082P00AtanPositive
    q11EdgeS000G010082P00AtanReduced_exact q11EdgeS000G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00AtanMagnitude = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (10781870215063829275671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10689656804213829275670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P00AtanShifted.lo = N3.frac (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fa40e401fe5937
  have hBridge24 : q11EdgeS000G010082P00AtanShifted.hi = N3.frac (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f05432e4e5edc9a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (101716259684889083008001844556648967772664616696416729043064111616549112189960307421251647054588090892411578654143199796769203253037788033541900484007261287307 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P00AtanShifted.hi) = N3.frac (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (101716259674072224281156929077804557245613063481473864149554621965376998886197627737035574416230615689313602734347659050074169108458081415802535880921546050677 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P00AtanShifted.lo) = N3.frac (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P00AtanPositive.lo = N3.frac (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787c644d51318055
  have hBridge46 : q11EdgeS000G010082P00AtanPositive.hi = N3.frac (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e5e75b7362ba42
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P00AtanShifted.hi) = q11EdgeS000G010082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P00AtanShifted.lo) = q11EdgeS000G010082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P00AtanValue_exact : atanI q11EdgeS000G010082P00AtanArgument = q11EdgeS000G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P00AtanArgument q11EdgeS000G010082P00AtanMagnitude q11EdgeS000G010082P00AtanPositive q11EdgeS000G010082P00AtanValue
    q11EdgeS000G010082P00AtanMagnitude_exact q11EdgeS000G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00AtanArgument = N3.frac (10781870215063829275671) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (10781870215063829275671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781870215063829275671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P00AtanPositive.lo = N3.frac (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787c644d51318055
  have hBridge10 : q11EdgeS000G010082P00AtanPositive.hi = N3.frac (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e5e75b7362ba42
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1717705332775 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63603309678191247104896993800979335020170176611239030926818415810048107842742084119434869774257613714450339494311269704641983449374771153057289361460571052316365288441380864 rfl
  have hInt13 : (354388731364790670261866248996572412260037538683908052805500850616918011580532210723262118545596673837989786401119799197101601022587628250562151016485341937676939497625713889 : Int) * 1099511627776 < ((1717705332775 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163242659449011384487017052189173286228443117179545358984373675999013964248101862533975747623927544376106107715728643216296772429255086585538377600483185747683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P00AtanPositive.lo) = N3.frac (1717705332775) 1099511627776 := root129_rdn_cert (1717705332775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1717705332777 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63603310925290201223252117382180177380349644070666814618266612288640592731030566484927248399783797773403016566359275675051428626951684325948781072600752260452188709084725247 rfl
  have hInt17 : (354388731364996985470040214931511335469858901539571074534743289370783511008568752078383937859876986771999522439461805705531812346173298903914620152230071183123267136634651423 : Int) * 1099511627776 ≤ (1717705332777 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163242658201912430368661928607972443868263649720117575292925479520421479359813380168483368998401360317153430643680637245887327251678173412646885889343004539547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G010082P00AtanPositive.hi) = N3.frac (1717705332777) 1099511627776 := root129_rup_cert (1717705332777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P00AtanValue.lo = N3.frac (1717705332775) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P00AtanValue.hi = N3.frac (1717705332777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717705332775 : Int) * 1099511627776 = (1717705332775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P00AtanPositive.lo) = q11EdgeS000G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717705332777 : Int) * 1099511627776 = (1717705332777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P00AtanPositive.hi) = q11EdgeS000G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P00 : EV := ⟨⟨((-517401672933 : Rat) / 1099511627776), ((-258700836465 : Rat) / 549755813888)⟩, ⟨((844864560901 : Rat) / 1099511627776), ((422432280451 : Rat) / 549755813888)⟩, ⟨((1717705332775 : Rat) / 1099511627776), ((1717705332777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P00AtU_exact : edge q11EdgeS000G010082P00U q11EdgeS000G010082Y = q11EdgeS000G010082P00 := by
  refine q11Edge082_exact q11EdgeS000G010082P00U q11EdgeS000G010082Y q11EdgeS000G010082P00LogArgument q11EdgeS000G010082P00AtanArgument q11EdgeS000G010082P00LogValue q11EdgeS000G010082P00AtanValue q11EdgeS000G010082P00
    q11EdgeS000G010082P00LogArgument_exact q11EdgeS000G010082P00AtanArgument_exact q11EdgeS000G010082P00LogValue_exact q11EdgeS000G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P00U = N3.frac (10781870215063829275671) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (10781870215063829275671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781870215063829275671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P00LogValue.lo = N3.frac (844864560901) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082P00LogValue.hi = N3.frac (422432280451) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844864560901 : Int) * (1099511627776 : Int) = (844864560901 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) = N3.frac (844864560901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422432280451 : Int) * (549755813888 : Int) = (422432280451 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) = N3.frac (422432280451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P00AtanValue.lo = N3.frac (1717705332775) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P00AtanValue.hi = N3.frac (1717705332777) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844864560901 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254647066875 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254647066875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8796663537136255381777974034432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781870215063829275671 : Int) * (-254647066875 : Int) * (8796663537136255381777974034432 : Int) = (-4392914601108687305528601515997 : Int) * 5000324300190331645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-4392914601108687305528601515997) (8796663537136255381777974034432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1717705332775 : Int) * (8590491735484624396267552768 : Int) = (247492918078776633763671875 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.lo) = N3.frac (247492918078776633763671875) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8796663537136255381777974034432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8796663537136255381777974034432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4392914601108687305528601515997 : Int) * 8590491735484624396267552768 + (247492918078776633763671875 : Int) * 8796663537136255381777974034432) * (8796663537136255381777974034432 : Int) = (-4139481852996020032554601515997 : Int) * 8796663537136255381777974034432 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.lo)) = N3.frac (-4139481852996020032554601515997) (8796663537136255381777974034432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422432280451 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127323533437 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127323533437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781870215063829275671 : Int) * (-127323533437 : Int) * (2748957355355079806805616885760000 : Int) = (-1372785812841073847870156059111227 : Int) * 5000324300190331645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1372785812841073847870156059111227) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1717705332777 : Int) * (8590491735484624396267552768 : Int) = (247492918079064800672578125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.hi) = N3.frac (247492918079064800672578125) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1372785812841073847870156059111227 : Int) * 8590491735484624396267552768 + (247492918079064800672578125 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (-1293588079055773111654931059111227 : Int) * 2748957355355079806805616885760000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.hi)) = N3.frac (-1293588079055773111654931059111227) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8796663537136255381777974034432 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-517401672933 : Int) * 8796663537136255381777974034432 ≤ (-4139481852996020032554601515997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6152978055433944933653370896384 rfl
  have hInt80 : (-4139481852996020032554601515997 : Int) * 1099511627776 < ((-517401672933 : Int)+1) * 8796663537136255381777974034432 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2643685481702310448124603138047 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.lo))) = N3.frac (-517401672933) 1099511627776 := root129_rdn_cert (-517401672933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-517401672930 : Int)-1) * 2748957355355079806805616885760000 < (-1293588079055773111654931059111227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2453676484396609799241436755918847 rfl
  have hInt84 : (-1293588079055773111654931059111227 : Int) * 1099511627776 ≤ (-517401672930 : Int) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295280870958470007564180129841152 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.hi))) = N3.frac (-517401672930) 1099511627776 := root129_rup_cert (-517401672930 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P00.g.lo = N3.frac (-517401672933) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-517401672933 : Int) * 1099511627776 = (-517401672933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.lo))) = q11EdgeS000G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P00.g.hi = N3.frac (-258700836465) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-517401672930 : Int) * 549755813888 = (-258700836465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P00AtanValue.hi))) = q11EdgeS000G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P00.l.lo = N3.frac (844864560901) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844864560901 : Int) * 1099511627776 = (844864560901 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.lo) = q11EdgeS000G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P00.l.hi = N3.frac (422432280451) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422432280451 : Int) * 549755813888 = (422432280451 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P00LogValue.hi) = q11EdgeS000G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P00.a.lo = N3.frac (1717705332775) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717705332775 : Int) * 1099511627776 = (1717705332775 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P00AtanValue.lo = q11EdgeS000G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P00.a.hi = N3.frac (1717705332777) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717705332777 : Int) * 1099511627776 = (1717705332777 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P00AtanValue.hi = q11EdgeS000G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P00_exact : edge (q11EdgeS000G010082X - pinnedEdge 0) q11EdgeS000G010082Y = q11EdgeS000G010082P00 := by
  rw [q11EdgeS000G010082P00U_exact]
  exact q11EdgeS000G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
