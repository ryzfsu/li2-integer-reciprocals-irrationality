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
def q11EdgeS000G010082P08U : Rat := ((5781545914873497630671 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082P08LogArgument : Rat := ((33434776478931019609474700367375850719910241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082P08AtanArgument : Rat := ((5781545914873497630671 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082P08U_exact : q11EdgeS000G010082X - pinnedEdge 8 = q11EdgeS000G010082P08U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (40 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (5781545914873497630671 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 8) = N3.frac (5781545914873497630671) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P08U = N3.frac (5781545914873497630671) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781545914873497630671 : Int) * 5000324300190331645000 = (5781545914873497630671 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 8) = q11EdgeS000G010082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P08LogArgument_exact : q11EdgeS000G010082P08U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P08LogArgument := by
  have hBridge1 : q11EdgeS000G010082P08U = N3.frac (5781545914873497630671) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781545914873497630671 : Int) * (5781545914873497630671 : Int) * (25003243107073929899141173135088406025000000 : Int) = (33426273165790428711752200367375850719910241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082P08U * q11EdgeS000G010082P08U) = N3.frac (33426273165790428711752200367375850719910241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08U ^ 2) = (q11EdgeS000G010082P08U * q11EdgeS000G010082P08U) := pow_two q11EdgeS000G010082P08U
  have hBridge8 : (q11EdgeS000G010082P08U ^ 2) = N3.frac (33426273165790428711752200367375850719910241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33426273165790428711752200367375850719910241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P08U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P08LogArgument = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 = (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P08U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P08AtanArgument_exact : q11EdgeS000G010082P08U / q11EdgeS000G010082Y = q11EdgeS000G010082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P08U = N3.frac (5781545914873497630671) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781545914873497630671 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (5781545914873497630671 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P08U / q11EdgeS000G010082Y) = N3.frac (5781545914873497630671) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P08AtanArgument = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781545914873497630671 : Int) * 92213410850000000000 = (5781545914873497630671 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P08U / q11EdgeS000G010082Y) = q11EdgeS000G010082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P08LogK : Int := 1
def q11EdgeS000G010082P08LogDown : Rat := ((91892893037 : Rat) / 137438953472)
def q11EdgeS000G010082P08LogUp : Rat := ((735143144297 : Rat) / 1099511627776)
def q11EdgeS000G010082P08LogY : Rat := ((-45546060435 : Rat) / 229331846509)
theorem q11EdgeS000G010082P08LogK_exact : logRed q11EdgeS000G010082P08LogArgument = q11EdgeS000G010082P08LogK := by
  have hBridge1 : q11EdgeS000G010082P08LogArgument = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7408284573569863760260412829860640701483361 : Int) * 33434776478931019609474700367375850719910241 + (-9906488440275309516893111595011176781343659 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P08LogArgument.num = (33434776478931019609474700367375850719910241 : Int) ∧ q11EdgeS000G010082P08LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (7408284573569863760260412829860640701483361) (-9906488440275309516893111595011176781343659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33434776478931019609474700367375850719910241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33434776478931019609474700367375850719910241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33434776478931019609474700367375850719910241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33434776478931019609474700367375850719910241 : Int) * 1 * (25003243107073929899141173135088406025000000 : Int) = (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P08LogArgument / pow2z (0 : Int)) = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt41 : (4 : Int) * 25003243107073929899141173135088406025000000 < (33434776478931019609474700367375850719910241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291357008497339231859408561773928059730722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33434776478931019609474700367375850719910241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G010082P08LogDown_exact : rdn (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK) = q11EdgeS000G010082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogArgument = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50006486214147859798282346270176812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33434776478931019609474700367375850719910241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK) = N3.frac (33434776478931019609474700367375850719910241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50006486214147859798282346270176812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735143144296 : Int) * 50006486214147859798282346270176812050000000 ≤ (33434776478931019609474700367375850719910241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12928286864647296177257288334868967722454016 rfl
  have hInt18 : (33434776478931019609474700367375850719910241 : Int) * 1099511627776 < ((735143144296 : Int)+1) * 50006486214147859798282346270176812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37078199349500563621025057935307844327545983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK)) = N3.frac (735143144296) 1099511627776 := root129_rdn_cert (735143144296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P08LogDown = N3.frac (91892893037) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735143144296 : Int) * 137438953472 = (91892893037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK)) = q11EdgeS000G010082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P08LogUp_exact : rup (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK) = q11EdgeS000G010082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogArgument = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50006486214147859798282346270176812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33434776478931019609474700367375850719910241 : Int) * 1 * (50006486214147859798282346270176812050000000 : Int) = (33434776478931019609474700367375850719910241 : Int) * 25003243107073929899141173135088406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK) = N3.frac (33434776478931019609474700367375850719910241) (50006486214147859798282346270176812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50006486214147859798282346270176812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735143144297 : Int)-1) * 50006486214147859798282346270176812050000000 < (33434776478931019609474700367375850719910241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12928286864647296177257288334868967722454015 rfl
  have hInt18 : (33434776478931019609474700367375850719910241 : Int) * 1099511627776 ≤ (735143144297 : Int) * 50006486214147859798282346270176812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37078199349500563621025057935307844327545984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK)) = N3.frac (735143144297) 1099511627776 := root129_rup_cert (735143144297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P08LogUp = N3.frac (735143144297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735143144297 : Int) * 1099511627776 = (735143144297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P08LogArgument / pow2z q11EdgeS000G010082P08LogK)) = q11EdgeS000G010082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P08LogY_exact : logCoordinate q11EdgeS000G010082P08LogDown = q11EdgeS000G010082P08LogY := by
  have hBridge1 : q11EdgeS000G010082P08LogDown = N3.frac (91892893037) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91892893037 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45546060435 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P08LogDown - (1 : Rat)) = N3.frac (-45546060435) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91892893037 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229331846509 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P08LogDown + (1 : Rat)) = N3.frac (229331846509) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45546060435 : Int) * 137438953472 * (229331846509 : Int) = (-45546060435 : Int) * 137438953472 * (229331846509 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P08LogDown - (1 : Rat)) / (q11EdgeS000G010082P08LogDown + (1 : Rat))) = N3.frac (-45546060435) (229331846509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P08LogDown = ((q11EdgeS000G010082P08LogDown - (1 : Rat)) / (q11EdgeS000G010082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P08LogDown = N3.frac (-45546060435) (229331846509) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt23 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45546060435 : Int) * 229331846509 = (-45546060435 : Int) * 229331846509 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P08LogDown = q11EdgeS000G010082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P08LogH0 : Rat := ((31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652 : Rat) / 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877)
def q11EdgeS000G010082P08LogH1 : Rat := ((603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637 : Rat) / 1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551)
def q11EdgeS000G010082P08LogH2 : Rat := ((11527102392718357007437987871826643736025566169965497457228921134612832 : Rat) / 56007596614679787770500278597523817635304842996474245054573632388689785)
def q11EdgeS000G010082P08LogH3 : Rat := ((31389917418157240267294567345151763388826818471 : Rat) / 212984597076881910178315324255286953469678343197)
def q11EdgeS000G010082P08LogH4 : Rat := ((597194046645840941860916 : Rat) / 5206716486499526013221019)
def q11EdgeS000G010082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P08LogP1 : Rat := ((2074443621148672389225 : Rat) / 52593095823227535487081)
def q11EdgeS000G010082P08LogP2 : Rat := ((4303316337324416619915364246767869896100625 : Rat) / 2766033728271193638679419795523207187917900561)
def q11EdgeS000G010082P08LogP3 : Rat := ((8926987125747504586190805984411193493576996006780357429765765625 : Rat) / 145474276921246202001299424928633292559233358432400636505386058152441)
def q11EdgeS000G010082P08LogP4 : Rat := ((18518531499083232250057459184121057851178344080131851906103868063845084632580125390625 : Rat) / 7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721)
def q11EdgeS000G010082P08LogP5 : Rat := ((38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625 : Rat) / 402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401)
def q11EdgeS000G010082P08LogP6 : Rat := ((79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625 : Rat) / 21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481)
theorem q11EdgeS000G010082P08LogH6_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 6 0 = q11EdgeS000G010082P08LogH6 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P08LogH5_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 5 1 = q11EdgeS000G010082P08LogH5 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52593095823227535487081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH6)) = q11EdgeS000G010082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 5 0 q11EdgeS000G010082P08LogH6 q11EdgeS000G010082P08LogH5 q11EdgeS000G010082P08LogH6_exact hBridge32
theorem q11EdgeS000G010082P08LogH4_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 4 2 = q11EdgeS000G010082P08LogH4 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH4 = N3.frac (597194046645840941860916) (5206716486499526013221019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578524054055502890357891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (1 : Int) * (578524054055502890357891 : Int) = (2074443621148672389225 : Int) * 52593095823227535487081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH5) = N3.frac (2074443621148672389225) (578524054055502890357891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (578524054055502890357891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5206716486499526013221019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 578524054055502890357891 + (2074443621148672389225 : Int) * 9) * (5206716486499526013221019 : Int) = (597194046645840941860916 : Int) * 9 * 578524054055502890357891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH5)) = N3.frac (597194046645840941860916) (5206716486499526013221019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5206716486499526013221019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5206716486499526013221019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597194046645840941860916 : Int) * 5206716486499526013221019 = (597194046645840941860916 : Int) * 5206716486499526013221019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH5)) = q11EdgeS000G010082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 4 1 q11EdgeS000G010082P08LogH5 q11EdgeS000G010082P08LogH4 q11EdgeS000G010082P08LogH5_exact hBridge32
theorem q11EdgeS000G010082P08LogH3_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 3 3 = q11EdgeS000G010082P08LogH3 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH3 = N3.frac (31389917418157240267294567345151763388826818471) (212984597076881910178315324255286953469678343197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH4 = N3.frac (597194046645840941860916) (5206716486499526013221019) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5206716486499526013221019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30426371010983130025473617750755279067096906171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (597194046645840941860916 : Int) * (30426371010983130025473617750755279067096906171 : Int) = (137649486739158605974421370628069188818558900 : Int) * 52593095823227535487081 * 5206716486499526013221019 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH4) = N3.frac (137649486739158605974421370628069188818558900) (30426371010983130025473617750755279067096906171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30426371010983130025473617750755279067096906171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212984597076881910178315324255286953469678343197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30426371010983130025473617750755279067096906171 + (137649486739158605974421370628069188818558900 : Int) * 7) * (212984597076881910178315324255286953469678343197 : Int) = (31389917418157240267294567345151763388826818471 : Int) * 7 * 30426371010983130025473617750755279067096906171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH4)) = N3.frac (31389917418157240267294567345151763388826818471) (212984597076881910178315324255286953469678343197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212984597076881910178315324255286953469678343197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212984597076881910178315324255286953469678343197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31389917418157240267294567345151763388826818471 : Int) * 212984597076881910178315324255286953469678343197 = (31389917418157240267294567345151763388826818471 : Int) * 212984597076881910178315324255286953469678343197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH4)) = q11EdgeS000G010082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 3 2 q11EdgeS000G010082P08LogH4 q11EdgeS000G010082P08LogH3 q11EdgeS000G010082P08LogH4_exact hBridge32
theorem q11EdgeS000G010082P08LogH2_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 2 4 = q11EdgeS000G010082P08LogH2 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH2 = N3.frac (11527102392718357007437987871826643736025566169965497457228921134612832) (56007596614679787770500278597523817635304842996474245054573632388689785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH3 = N3.frac (31389917418157240267294567345151763388826818471) (212984597076881910178315324255286953469678343197) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212984597076881910178315324255286953469678343197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11201519322935957554100055719504763527060968599294849010914726477737957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (31389917418157240267294567345151763388826818471 : Int) * (11201519322935957554100055719504763527060968599294849010914726477737957 : Int) = (65116613956479890667586430464376041792919514134129689262838931374975 : Int) * 52593095823227535487081 * 212984597076881910178315324255286953469678343197 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH3) = N3.frac (65116613956479890667586430464376041792919514134129689262838931374975) (11201519322935957554100055719504763527060968599294849010914726477737957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11201519322935957554100055719504763527060968599294849010914726477737957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56007596614679787770500278597523817635304842996474245054573632388689785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11201519322935957554100055719504763527060968599294849010914726477737957 + (65116613956479890667586430464376041792919514134129689262838931374975 : Int) * 5) * (56007596614679787770500278597523817635304842996474245054573632388689785 : Int) = (11527102392718357007437987871826643736025566169965497457228921134612832 : Int) * 5 * 11201519322935957554100055719504763527060968599294849010914726477737957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH3)) = N3.frac (11527102392718357007437987871826643736025566169965497457228921134612832) (56007596614679787770500278597523817635304842996474245054573632388689785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56007596614679787770500278597523817635304842996474245054573632388689785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56007596614679787770500278597523817635304842996474245054573632388689785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11527102392718357007437987871826643736025566169965497457228921134612832 : Int) * 56007596614679787770500278597523817635304842996474245054573632388689785 = (11527102392718357007437987871826643736025566169965497457228921134612832 : Int) * 56007596614679787770500278597523817635304842996474245054573632388689785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH3)) = q11EdgeS000G010082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 2 3 q11EdgeS000G010082P08LogH3 q11EdgeS000G010082P08LogH2 q11EdgeS000G010082P08LogH3_exact hBridge32
theorem q11EdgeS000G010082P08LogH1_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 1 5 = q11EdgeS000G010082P08LogH1 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH1 = N3.frac (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637) (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH2 = N3.frac (11527102392718357007437987871826643736025566169965497457228921134612832) (56007596614679787770500278597523817635304842996474245054573632388689785) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56007596614679787770500278597523817635304842996474245054573632388689785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (11527102392718357007437987871826643736025566169965497457228921134612832 : Int) * (589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517 : Int) = (4782464805780438879449407174519694693793776764689225823682471745438311519999331915756707040 : Int) * 52593095823227535487081 * 56007596614679787770500278597523817635304842996474245054573632388689785 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH2) = N3.frac (4782464805780438879449407174519694693793776764689225823682471745438311519999331915756707040) (589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517 + (4782464805780438879449407174519694693793776764689225823682471745438311519999331915756707040 : Int) * 3) * (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 : Int) = (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637 : Int) * 3 * 589122579116905640490236403422594535870419731387137625275979182308340482159721604549076833517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH2)) = N3.frac (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637) (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637 : Int) * 1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 = (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637 : Int) * 1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH2)) = q11EdgeS000G010082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 1 4 q11EdgeS000G010082P08LogH2 q11EdgeS000G010082P08LogH1 q11EdgeS000G010082P08LogH2_exact hBridge32
theorem q11EdgeS000G010082P08LogH0_exact : hsum (q11EdgeS000G010082P08LogY ^ 2) 0 6 = q11EdgeS000G010082P08LogH0 := by
  have hBridge1 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt2 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge6 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge8 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P08LogH0 = N3.frac (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652) (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P08LogH1 = N3.frac (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637) (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551) := rfl
  have hInt19 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2074443621148672389225 : Int) * (603469973534246957128584624946153619951801061681205302747026597544655416719719600296346954637 : Int) * (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) = (417288145717625582681645621485239555709472411839240256352326496543661530626301836392161791599206980120811827528775 : Int) * 52593095823227535487081 * 1767367737350716921470709210267783607611259194161412875827937546925021446479164813647230500551 := rfl
  have hBridge23 : ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH1) = N3.frac (417288145717625582681645621485239555709472411839240256352326496543661530626301836392161791599206980120811827528775) (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 + (417288145717625582681645621485239555709472411839240256352326496543661530626301836392161791599206980120811827528775 : Int) * 1) * (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) = (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652 : Int) * 1 * 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH1)) = N3.frac (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652) (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652 : Int) * 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 = (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652 : Int) * 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P08LogY ^ 2) * q11EdgeS000G010082P08LogH1)) = q11EdgeS000G010082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 0 5 q11EdgeS000G010082P08LogH1 q11EdgeS000G010082P08LogH0 q11EdgeS000G010082P08LogH1_exact hBridge32
theorem q11EdgeS000G010082P08LogP0_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P08LogP0 := by
  have hBridge1 : q11EdgeS000G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P08LogP1_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P08LogP1 := by
  have hBridge1 : q11EdgeS000G010082P08LogP1 = N3.frac (2074443621148672389225) (52593095823227535487081) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2074443621148672389225 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 1 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP0 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2074443621148672389225 : Int) * 52593095823227535487081 = (2074443621148672389225 : Int) * 52593095823227535487081 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP0 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 0 q11EdgeS000G010082P08LogP0 q11EdgeS000G010082P08LogP1 q11EdgeS000G010082P08LogP0_exact hBridge19
theorem q11EdgeS000G010082P08LogP2_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P08LogP2 := by
  have hBridge1 : q11EdgeS000G010082P08LogP2 = N3.frac (4303316337324416619915364246767869896100625) (2766033728271193638679419795523207187917900561) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP1 = N3.frac (2074443621148672389225) (52593095823227535487081) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2766033728271193638679419795523207187917900561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2074443621148672389225 : Int) * (2074443621148672389225 : Int) * (2766033728271193638679419795523207187917900561 : Int) = (4303316337324416619915364246767869896100625 : Int) * 52593095823227535487081 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP1 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (4303316337324416619915364246767869896100625) (2766033728271193638679419795523207187917900561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2766033728271193638679419795523207187917900561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2766033728271193638679419795523207187917900561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4303316337324416619915364246767869896100625 : Int) * 2766033728271193638679419795523207187917900561 = (4303316337324416619915364246767869896100625 : Int) * 2766033728271193638679419795523207187917900561 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP1 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 1 q11EdgeS000G010082P08LogP1 q11EdgeS000G010082P08LogP2 q11EdgeS000G010082P08LogP1_exact hBridge19
theorem q11EdgeS000G010082P08LogP3_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P08LogP3 := by
  have hBridge1 : q11EdgeS000G010082P08LogP3 = N3.frac (8926987125747504586190805984411193493576996006780357429765765625) (145474276921246202001299424928633292559233358432400636505386058152441) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP2 = N3.frac (4303316337324416619915364246767869896100625) (2766033728271193638679419795523207187917900561) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (2766033728271193638679419795523207187917900561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145474276921246202001299424928633292559233358432400636505386058152441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4303316337324416619915364246767869896100625 : Int) * (2074443621148672389225 : Int) * (145474276921246202001299424928633292559233358432400636505386058152441 : Int) = (8926987125747504586190805984411193493576996006780357429765765625 : Int) * 2766033728271193638679419795523207187917900561 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP2 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (8926987125747504586190805984411193493576996006780357429765765625) (145474276921246202001299424928633292559233358432400636505386058152441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145474276921246202001299424928633292559233358432400636505386058152441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145474276921246202001299424928633292559233358432400636505386058152441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8926987125747504586190805984411193493576996006780357429765765625 : Int) * 145474276921246202001299424928633292559233358432400636505386058152441 = (8926987125747504586190805984411193493576996006780357429765765625 : Int) * 145474276921246202001299424928633292559233358432400636505386058152441 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP2 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 2 q11EdgeS000G010082P08LogP2 q11EdgeS000G010082P08LogP3 q11EdgeS000G010082P08LogP2_exact hBridge19
theorem q11EdgeS000G010082P08LogP4_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P08LogP4 := by
  have hBridge1 : q11EdgeS000G010082P08LogP4 = N3.frac (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625) (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP3 = N3.frac (8926987125747504586190805984411193493576996006780357429765765625) (145474276921246202001299424928633292559233358432400636505386058152441) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (145474276921246202001299424928633292559233358432400636505386058152441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8926987125747504586190805984411193493576996006780357429765765625 : Int) * (2074443621148672389225 : Int) * (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 : Int) = (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625 : Int) * 145474276921246202001299424928633292559233358432400636505386058152441 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP3 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625) (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625 : Int) * 7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 = (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625 : Int) * 7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP3 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 3 q11EdgeS000G010082P08LogP3 q11EdgeS000G010082P08LogP4 q11EdgeS000G010082P08LogP3_exact hBridge19
theorem q11EdgeS000G010082P08LogP5_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P08LogP5 := by
  have hBridge1 : q11EdgeS000G010082P08LogP5 = N3.frac (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625) (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP4 = N3.frac (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625) (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18518531499083232250057459184121057851178344080131851906103868063845084632580125390625 : Int) * (2074443621148672389225 : Int) * (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 : Int) = (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625 : Int) * 7650942585933839486886187057436292673641814693339449678908820549458967300775605253884114721 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP4 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625) (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625 : Int) * 402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 = (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625 : Int) * 402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP4 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 4 q11EdgeS000G010082P08LogP4 q11EdgeS000G010082P08LogP5 q11EdgeS000G010082P08LogP4_exact hBridge19
theorem q11EdgeS000G010082P08LogP6_exact : (q11EdgeS000G010082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P08LogP6 := by
  have hBridge1 : q11EdgeS000G010082P08LogP6 = N3.frac (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625) (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481) := rfl
  have hBridge2 : q11EdgeS000G010082P08LogP5 = N3.frac (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625) (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401) := rfl
  have hBridge3 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hInt4 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge8 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge10 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge9.trans hBridge8
  have hInt11 : (402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38415649541313972812100298123719408051585080062741761921506197344373388974326993460560182971199305166015625 : Int) * (2074443621148672389225 : Int) * (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 : Int) = (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625 : Int) * 402386756560030693020025609673738464986841471523034998905315915566769985592623437514154717629603015093171217419401 * 52593095823227535487081 := rfl
  have hBridge15 : (q11EdgeS000G010082P08LogP5 * (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625) (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625 : Int) * 21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 = (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625 : Int) * 21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 := rfl
  have hBridge19 : (q11EdgeS000G010082P08LogP5 * (q11EdgeS000G010082P08LogY ^ 2)) = q11EdgeS000G010082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08LogY ^ 2) 5 q11EdgeS000G010082P08LogP5 q11EdgeS000G010082P08LogP6 q11EdgeS000G010082P08LogP5_exact hBridge19
def q11EdgeS000G010082P08LogPositive : QI := ⟨((319508214285 : Rat) / 1099511627776), ((19969263607 : Rat) / 68719476736)⟩
theorem q11EdgeS000G010082P08LogPositive_exact : logPos q11EdgeS000G010082P08LogArgument q11EdgeS000G010082P08LogK = q11EdgeS000G010082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P08LogArgument q11EdgeS000G010082P08LogK q11EdgeS000G010082P08LogDown q11EdgeS000G010082P08LogUp q11EdgeS000G010082P08LogY q11EdgeS000G010082P08LogH0 q11EdgeS000G010082P08LogP6 q11EdgeS000G010082P08LogPositive
    q11EdgeS000G010082P08LogDown_exact q11EdgeS000G010082P08LogUp_exact q11EdgeS000G010082P08LogY_exact q11EdgeS000G010082P08LogH0_exact q11EdgeS000G010082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08LogDown = N3.frac (91892893037) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G010082P08LogUp = N3.frac (735143144297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P08LogY = N3.frac (-45546060435) (229331846509) := rfl
  have hBridge7 : q11EdgeS000G010082P08LogH0 = N3.frac (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652) (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877) := rfl
  have hBridge8 : q11EdgeS000G010082P08LogP6 = N3.frac (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625) (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91892893037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91892893036 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229331846509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229331846508 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45546060435 : Int) * 1 < (0 : Int) * 229331846509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45546060434 rfl
  have hBridge16 : q11EdgeS000G010082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P08LogY) = N3.frac (45546060435) (229331846509) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45546060435) (229331846509))
  have hInt18 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45546060435 : Int) * (31401068400839988945223617566363101359696265719112935172061651995184950421258306524982075049078639142294995568822652 : Int) * (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) = (-1430194959108226941263886790266901437682756791686536479936957125318632080889109537732588427477041289442524432775653709788973620 : Int) * 229331846509 * 30983780255122363362541971944877861803986793307273694915709325498641288890632004688589913257479432162174183741293877 := rfl
  have hBridge22 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0) = N3.frac (-1430194959108226941263886790266901437682756791686536479936957125318632080889109537732588427477041289442524432775653709788973620) (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1430194959108226941263886790266901437682756791686536479936957125318632080889109537732588427477041289442524432775653709788973620 : Int) * (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) = (-2860389918216453882527773580533802875365513583373072959873914250637264161778219075465176854954082578885048865551307419577947240 : Int) * 1 * 7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) = N3.frac (-2860389918216453882527773580533802875365513583373072959873914250637264161778219075465176854954082578885048865551307419577947240) (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4853296031046500198990510159632075488953093351275910990832668570794786230246717871217127462442114716291862861047575583498802925153112057871563492829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45546060435 : Int) * (79691099143261693259166318738799638138894857313460783689659964442058970269776706201691252955389658530504819330269553242431640625 : Int) * (4853296031046500198990510159632075488953093351275910990832668570794786230246717871217127462442114716291862861047575583498802925153112057871563492829 : Int) = (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 229331846509 * 21162765245759425356472134503237544369678092013046291687688704610877442565521840369987300909436618555752714850468014479814476158394258481 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) = N3.frac (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875) (4853296031046500198990510159632075488953093351275910990832668570794786230246717871217127462442114716291862861047575583498802925153112057871563492829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229331846509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45546060435 : Int) * (-45546060435 : Int) * (52593095823227535487081 : Int) = (2074443621148672389225 : Int) * 229331846509 * 229331846509 := rfl
  have hBridge37 : (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) = N3.frac (2074443621148672389225) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P08LogY ^ 2) = (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogY) := pow_two q11EdgeS000G010082P08LogY
  have hBridge39 : (q11EdgeS000G010082P08LogY ^ 2) = N3.frac (2074443621148672389225) (52593095823227535487081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52593095823227535487081 - (2074443621148672389225 : Int) * 1) * (52593095823227535487081 : Int) = (50518652202078863097856 : Int) * 1 * 52593095823227535487081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2)) = N3.frac (50518652202078863097856) (52593095823227535487081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4853296031046500198990510159632075488953093351275910990832668570794786230246717871217127462442114716291862861047575583498802925153112057871563492829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52593095823227535487081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4661866170614056563827252858447193730246061215681460841352011560412248617521647691803346610925753972158321151186654932434591894205800649311391842304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50518652202078863097856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 52593095823227535487081 * (4661866170614056563827252858447193730246061215681460841352011560412248617521647691803346610925753972158321151186654932434591894205800649311391842304 : Int) = (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 4853296031046500198990510159632075488953093351275910990832668570794786230246717871217127462442114716291862861047575583498802925153112057871563492829 * (50518652202078863097856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))) = N3.frac (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875) (4661866170614056563827252858447193730246061215681460841352011560412248617521647691803346610925753972158321151186654932434591894205800649311391842304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4661866170614056563827252858447193730246061215681460841352011560412248617521647691803346610925753972158321151186654932434591894205800649311391842304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * (2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 : Int) = (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 1 * 4661866170614056563827252858447193730246061215681460841352011560412248617521647691803346610925753972158321151186654932434591894205800649311391842304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2)))) = N3.frac (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875) (2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G010082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G010082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G010082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735143144297 : Int) * 137438953472 - (91892893037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735143144296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91892893037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (735143144296 : Int) = (1 : Int) * 1099511627776 * (91892893037 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) / q11EdgeS000G010082P08LogDown) = N3.frac (1) (735143144296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2860389918216453882527773580533802875365513583373072959873914250637264161778219075465176854954082578885048865551307419577947240 : Int) * 2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 - (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393) * (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) = (-6568320181803211008302188363958699983390406501502869373591389044508612862393176537748631275220616224842693802529176680658298386427361834719327526645 : Int) * 7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 * 2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) = N3.frac (-6568320181803211008302188363958699983390406501502869373591389044508612862393176537748631275220616224842693802529176680658298386427361834719327526645) (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6568320181803211008302188363958699983390406501502869373591389044508612862393176537748631275220616224842693802529176680658298386427361834719327526645 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) * (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Int) = (2260893674506195516584636035583595515579589469279982573696182407670681828199536922382344175914858304485898369926640239053146481186298670710128914516058876727318919 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogK : Rat) * L2.lo)) = N3.frac (2260893674506195516584636035583595515579589469279982573696182407670681828199536922382344175914858304485898369926640239053146481186298670710128914516058876727318919) (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2860389918216453882527773580533802875365513583373072959873914250637264161778219075465176854954082578885048865551307419577947240 : Int) * 2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 + (3629615617710573804202421270993841298030236095309586592931715025077968915741118114617469106317049746404385792275213296820241710262451171875 : Int) * 7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393) * (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) = (-6568320130988592360354155105124802189476628329079564039257176743464602511301611717372977670576048736403997352867775588805312230943977891045011120395 : Int) * 7105567537736306695671800630132914011984013127006799475662744728114323951916345787246670330809897332840207901480770765225525393 * 2330933085307028281913626429223596865123030607840730420676005780206124308760823845901673305462876986079160575593327466217295947102900324655695921152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) = N3.frac (-6568320130988592360354155105124802189476628329079564039257176743464602511301611717372977670576048736403997352867775588805312230943977891045011120395) (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735143144296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6568320130988592360354155105124802189476628329079564039257176743464602511301611717372977670576048736403997352867775588805312230943977891045011120395 : Int) * 735143144296 + (1 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) * (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) = (-6568320130966397320212993881030448583326917014305272047653301181197256012004995402374701174805829228799835890876745538092075357918874963316027449611 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 * 735143144296 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) / q11EdgeS000G010082P08LogDown)) = N3.frac (-6568320130966397320212993881030448583326917014305272047653301181197256012004995402374701174805829228799835890876745538092075357918874963316027449611) (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6568320130966397320212993881030448583326917014305272047653301181197256012004995402374701174805829228799835890876745538092075357918874963316027449611 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064) * (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Int) = (2260893698747077287722594092284016180384470027390297183220884993637861109116186347810435687915949671713533574618847232856541348386024853488878928183985809192199801 : Int) * 16316531597149197973395385004565178055861214254885112944732040461442870161325766921311713138240138902554124029153292263521071629720302272589871448064 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) / q11EdgeS000G010082P08LogDown)) + ((q11EdgeS000G010082P08LogK : Rat) * L2.hi)) = N3.frac (2260893698747077287722594092284016180384470027390297183220884993637861109116186347810435687915949671713533574618847232856541348386024853488878928183985809192199801) (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319508214285 : Int) * 7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 ≤ (2260893674506195516584636035583595515579589469279982573696182407670681828199536922382344175914858304485898369926640239053146481186298670710128914516058876727318919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695332651785243422925356906477722431573319733295163975009581582526553501520375216323115508271974500786064802382017603092152079067471348462730842708548317970694144 rfl
  have hInt115 : (2260893674506195516584636035583595515579589469279982573696182407670681828199536922382344175914858304485898369926640239053146481186298670710128914516058876727318919 : Int) * 1099511627776 < ((319508214285 : Int)+1) * 7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5084995906730876521358788927760891677399808707030150043588994229547569004299787996124867822569156186238110855440253869610385280990503596886901157291451682029305855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogK : Rat) * L2.lo))) = N3.frac (319508214285) 1099511627776 := root129_rdn_cert (319508214285 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319508217712 : Int)-1) * 7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 < (2260893698747077287722594092284016180384470027390297183220884993637861109116186347810435687915949671713533574618847232856541348386024853488878928183985809192199801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421066085020473088934957548548080966762658072748910235338715888469231694017233366941232315516804998211725921982187873853442648995634971228088680600146839733272575 rfl
  have hInt119 : (2260893698747077287722594092284016180384470027390297183220884993637861109116186347810435687915949671713533574618847232856541348386024853488878928183985809192199801 : Int) * 1099511627776 ≤ (319508217712 : Int) * 7780328558516119944284145834238614108973128440325314018598575812074122505820163212447983330841130687024175657822271472702537360057974945349632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7359262473495646855349188285690533142210470367576403783259859923604890811802929845506751015324325688812449735840083598849094711062339974121543319399853160266727424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) / q11EdgeS000G010082P08LogDown)) + ((q11EdgeS000G010082P08LogK : Rat) * L2.hi))) = N3.frac (319508217712) 1099511627776 := root129_rup_cert (319508217712 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P08LogPositive.lo = N3.frac (319508214285) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082P08LogPositive.hi = N3.frac (19969263607) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319508214285 : Int) * 1099511627776 = (319508214285 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogK : Rat) * L2.lo))) = q11EdgeS000G010082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319508217712 : Int) * 68719476736 = (19969263607 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P08LogY * q11EdgeS000G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P08LogY) * q11EdgeS000G010082P08LogP6) / ((1 : Rat) - (q11EdgeS000G010082P08LogY ^ 2))))) + ((q11EdgeS000G010082P08LogUp - q11EdgeS000G010082P08LogDown) / q11EdgeS000G010082P08LogDown)) + ((q11EdgeS000G010082P08LogK : Rat) * L2.hi))) = q11EdgeS000G010082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P08LogValue : QI := ⟨((319508214285 : Rat) / 1099511627776), ((19969263607 : Rat) / 68719476736)⟩
theorem q11EdgeS000G010082P08LogValue_exact : logI q11EdgeS000G010082P08LogArgument = q11EdgeS000G010082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P08LogArgument q11EdgeS000G010082P08LogK q11EdgeS000G010082P08LogPositive q11EdgeS000G010082P08LogValue q11EdgeS000G010082P08LogK_exact q11EdgeS000G010082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08LogArgument = N3.frac (33434776478931019609474700367375850719910241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (33434776478931019609474700367375850719910241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33434776478931019609474700367375850719910240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P08LogPositive.lo = N3.frac (319508214285) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082P08LogPositive.hi = N3.frac (19969263607) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G010082P08LogValue.lo = N3.frac (319508214285) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082P08LogValue.hi = N3.frac (19969263607) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319508214285 : Int) * 1099511627776 = (319508214285 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082P08LogPositive.lo = q11EdgeS000G010082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19969263607 : Int) * 68719476736 = (19969263607 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G010082P08LogPositive.hi = q11EdgeS000G010082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P08AtanMagnitude : Rat := ((5781545914873497630671 : Rat) / 92213410850000000000)
def q11EdgeS000G010082P08AtanReduced : Rat := ((92213410850000000000 : Rat) / 5781545914873497630671)
def q11EdgeS000G010082P08AtanRatio : Rat := ((92213410850000000000 : Rat) / 5781545914873497630671)
def q11EdgeS000G010082P08AtanDown : Rat := ((17536783233 : Rat) / 1099511627776)
def q11EdgeS000G010082P08AtanUp : Rat := ((8768391617 : Rat) / 549755813888)
def q11EdgeS000G010082P08AtanIndex : Nat := 0
theorem q11EdgeS000G010082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P08AtanArgument = q11EdgeS000G010082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P08AtanArgument = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (5781545914873497630671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781545914873497630671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P08AtanMagnitude = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781545914873497630671 : Int) * 92213410850000000000 = (5781545914873497630671 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P08AtanArgument = q11EdgeS000G010082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P08AtanMagnitude = q11EdgeS000G010082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P08AtanMagnitude = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (5781545914873497630671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5689332504023497630670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (5781545914873497630671 : Int) = (92213410850000000000 : Int) * 1 * (5781545914873497630671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P08AtanMagnitude) = N3.frac (92213410850000000000) (5781545914873497630671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P08AtanReduced = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hInt14 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 5781545914873497630671 = (92213410850000000000 : Int) * 5781545914873497630671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P08AtanMagnitude) = q11EdgeS000G010082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P08AtanIndex_exact : atIdx q11EdgeS000G010082P08AtanReduced = q11EdgeS000G010082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P08AtanReduced = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781545914873497630671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781545914873497630670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 5781545914873497630671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043838628073497630670 rfl
  have hBridge13 : q11EdgeS000G010082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P08AtanIndex]
theorem q11EdgeS000G010082P08AtanRatio_exact : (q11EdgeS000G010082P08AtanReduced - (q11EdgeS000G010082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P08AtanReduced * ((q11EdgeS000G010082P08AtanIndex : Rat) / 4)) = q11EdgeS000G010082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P08AtanReduced = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 5781545914873497630671) * (5781545914873497630671 : Int) = (92213410850000000000 : Int) * 5781545914873497630671 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P08AtanReduced - ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (5781545914873497630671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781545914873497630671 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P08AtanReduced * ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P08AtanReduced * ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (5781545914873497630671 : Int) = (92213410850000000000 : Int) * 5781545914873497630671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P08AtanReduced - ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P08AtanReduced * ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (5781545914873497630671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P08AtanRatio = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hInt35 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781545914873497630671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 5781545914873497630671 = (92213410850000000000 : Int) * 5781545914873497630671 := rfl
  have hBridge38 : ((q11EdgeS000G010082P08AtanReduced - ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P08AtanReduced * ((q11EdgeS000G010082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P08AtanDown_exact : rdn q11EdgeS000G010082P08AtanRatio = q11EdgeS000G010082P08AtanDown := by
  have hBridge1 : q11EdgeS000G010082P08AtanRatio = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hInt2 : 0 < (5781545914873497630671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17536783233 : Int) * 5781545914873497630671 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5687361203983580660657 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((17536783233 : Int)+1) * 5781545914873497630671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94184710889916970013 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P08AtanRatio) = N3.frac (17536783233) 1099511627776 := root129_rdn_cert (17536783233 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17536783233 : Int) * 1099511627776 = (17536783233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P08AtanRatio) = q11EdgeS000G010082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P08AtanUp_exact : rup q11EdgeS000G010082P08AtanRatio = q11EdgeS000G010082P08AtanUp := by
  have hBridge1 : q11EdgeS000G010082P08AtanRatio = N3.frac (92213410850000000000) (5781545914873497630671) := rfl
  have hInt2 : 0 < (5781545914873497630671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17536783234 : Int)-1) * 5781545914873497630671 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5687361203983580660656 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (17536783234 : Int) * 5781545914873497630671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94184710889916970014 rfl
  have hBridge5 : (rup q11EdgeS000G010082P08AtanRatio) = N3.frac (17536783234) 1099511627776 := root129_rup_cert (17536783234 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P08AtanUp = N3.frac (8768391617) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17536783234 : Int) * 549755813888 = (8768391617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P08AtanRatio) = q11EdgeS000G010082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P08AtanH0 : Rat := ((994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G010082P08AtanH1 : Rat := ((822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G010082P08AtanH2 : Rat := ((136022508115576374002266508054499215187141453697393901662989893761095745757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G010082P08AtanH3 : Rat := ((16073337789397164863557951286122049099567024873991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G010082P08AtanH4 : Rat := ((13295416166865469852377335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P08AtanP1 : Rat := ((307538766161229932289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P08AtanP2 : Rat := ((94580092691971664862840321813915524779521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P08AtanP3 : Rat := ((29087045009903725859497407085436807677212880129254072483853569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P08AtanP4 : Rat := ((8945393933621951927065995009990477675985420814042065983637189209605062975660989441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P08AtanP5 : Rat := ((2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P08AtanP6 : Rat := ((846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P08AtanH6_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 6 0 = q11EdgeS000G010082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P08AtanH5_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 5 1 = q11EdgeS000G010082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-307538766161229932289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH6)) = q11EdgeS000G010082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 5 0 q11EdgeS000G010082P08AtanH6 q11EdgeS000G010082P08AtanH5 q11EdgeS000G010082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0080a34f43db0c04 : q11EdgeS000G010082P08AtanH4 = N3.frac (13295416166865469852377335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanH4_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 4 2 = q11EdgeS000G010082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH4 = N3.frac (13295416166865469852377335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0080a34f43db0c04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-307538766161229932289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-307538766161229932289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH5) = N3.frac (-307538766161229932289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-307538766161229932289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295416166865469852377335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH5)) = N3.frac (13295416166865469852377335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295416166865469852377335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295416166865469852377335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH5)) = q11EdgeS000G010082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 4 1 q11EdgeS000G010082P08AtanH5 q11EdgeS000G010082P08AtanH4 q11EdgeS000G010082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a6361353fd6a9791 : q11EdgeS000G010082P08AtanH3 = N3.frac (16073337789397164863557951286122049099567024873991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanH3_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 3 3 = q11EdgeS000G010082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH3 = N3.frac (16073337789397164863557951286122049099567024873991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6361353fd6a9791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH4 = N3.frac (13295416166865469852377335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0080a34f43db0c04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-307538766161229932289 : Int) * (13295416166865469852377335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-454317320395319526083124822437730949747585535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH4) = N3.frac (-454317320395319526083124822437730949747585535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-454317320395319526083124822437730949747585535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073337789397164863557951286122049099567024873991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH4)) = N3.frac (16073337789397164863557951286122049099567024873991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073337789397164863557951286122049099567024873991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073337789397164863557951286122049099567024873991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH4)) = q11EdgeS000G010082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 3 2 q11EdgeS000G010082P08AtanH4 q11EdgeS000G010082P08AtanH3 q11EdgeS000G010082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1b100093137ebd5 : q11EdgeS000G010082P08AtanH2 = N3.frac (136022508115576374002266508054499215187141453697393901662989893761095745757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanH2_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 2 4 = q11EdgeS000G010082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH2 = N3.frac (136022508115576374002266508054499215187141453697393901662989893761095745757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1b100093137ebd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH3 = N3.frac (16073337789397164863557951286122049099567024873991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6361353fd6a9791
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-307538766161229932289 : Int) * (16073337789397164863557951286122049099567024873991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4943174471843875129479900541102106314961272405751622474756747687195399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH3) = N3.frac (-4943174471843875129479900541102106314961272405751622474756747687195399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4943174471843875129479900541102106314961272405751622474756747687195399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136022508115576374002266508054499215187141453697393901662989893761095745757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH3)) = N3.frac (136022508115576374002266508054499215187141453697393901662989893761095745757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136022508115576374002266508054499215187141453697393901662989893761095745757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136022508115576374002266508054499215187141453697393901662989893761095745757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH3)) = q11EdgeS000G010082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 2 3 q11EdgeS000G010082P08AtanH3 q11EdgeS000G010082P08AtanH2 q11EdgeS000G010082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12167e6b4fa629ec : q11EdgeS000G010082P08AtanH1 = N3.frac (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanH1_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 1 5 = q11EdgeS000G010082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH1 = N3.frac (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12167e6b4fa629ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH2 = N3.frac (136022508115576374002266508054499215187141453697393901662989893761095745757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1b100093137ebd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-307538766161229932289 : Int) * (136022508115576374002266508054499215187141453697393901662989893761095745757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-41832194316020243212665854856803318412781323323969114976457107258643869526350286492847069047773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH2) = N3.frac (-41832194316020243212665854856803318412781323323969114976457107258643869526350286492847069047773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-41832194316020243212665854856803318412781323323969114976457107258643869526350286492847069047773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH2)) = N3.frac (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH2)) = q11EdgeS000G010082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 1 4 q11EdgeS000G010082P08AtanH2 q11EdgeS000G010082P08AtanH1 q11EdgeS000G010082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68977944a07b987c : q11EdgeS000G010082P08AtanH0 = N3.frac (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanH0_exact : hsum (-q11EdgeS000G010082P08AtanDown ^ 2) 0 6 = q11EdgeS000G010082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge8 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (-307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P08AtanH0 = N3.frac (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68977944a07b987c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P08AtanH1 = N3.frac (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12167e6b4fa629ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-307538766161229932289 : Int) * (822229512246602320992445359310707154166802897137339409084681647689778662816967560899361862263438441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-84289149899223324692096576536254565780675970443287936570044816097898591433334751541465413050691140686048976707583240483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH1) = N3.frac (-84289149899223324692096576536254565780675970443287936570044816097898591433334751541465413050691140686048976707583240483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-84289149899223324692096576536254565780675970443287936570044816097898591433334751541465413050691140686048976707583240483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH1)) = N3.frac (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P08AtanDown ^ 2)) * q11EdgeS000G010082P08AtanH1)) = q11EdgeS000G010082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P08AtanDown ^ 2) 0 5 q11EdgeS000G010082P08AtanH1 q11EdgeS000G010082P08AtanH0 q11EdgeS000G010082P08AtanH1_exact hBridge33
theorem q11EdgeS000G010082P08AtanP0_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b899d39cb03048f : q11EdgeS000G010082P08AtanP1 = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP1_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP1 = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b899d39cb03048f
  have hBridge2 : q11EdgeS000G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP0 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307538766161229932289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (307538766161229932289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP0 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 0 q11EdgeS000G010082P08AtanP0 q11EdgeS000G010082P08AtanP1 q11EdgeS000G010082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_107e7966b36a48d2 : q11EdgeS000G010082P08AtanP2 = N3.frac (94580092691971664862840321813915524779521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP2_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP2 = N3.frac (94580092691971664862840321813915524779521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_107e7966b36a48d2
  have hBridge2 : q11EdgeS000G010082P08AtanP1 = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b899d39cb03048f
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307538766161229932289 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94580092691971664862840321813915524779521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP1 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (94580092691971664862840321813915524779521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94580092691971664862840321813915524779521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94580092691971664862840321813915524779521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP1 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 1 q11EdgeS000G010082P08AtanP1 q11EdgeS000G010082P08AtanP2 q11EdgeS000G010082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_89845883fb08e8a4 : q11EdgeS000G010082P08AtanP3 = N3.frac (29087045009903725859497407085436807677212880129254072483853569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP3_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP3 = N3.frac (29087045009903725859497407085436807677212880129254072483853569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89845883fb08e8a4
  have hBridge2 : q11EdgeS000G010082P08AtanP2 = N3.frac (94580092691971664862840321813915524779521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_107e7966b36a48d2
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94580092691971664862840321813915524779521 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29087045009903725859497407085436807677212880129254072483853569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP2 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (29087045009903725859497407085436807677212880129254072483853569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29087045009903725859497407085436807677212880129254072483853569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29087045009903725859497407085436807677212880129254072483853569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP2 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 2 q11EdgeS000G010082P08AtanP2 q11EdgeS000G010082P08AtanP3 q11EdgeS000G010082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0e4b5a696003821 : q11EdgeS000G010082P08AtanP4 = N3.frac (8945393933621951927065995009990477675985420814042065983637189209605062975660989441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP4_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP4 = N3.frac (8945393933621951927065995009990477675985420814042065983637189209605062975660989441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0e4b5a696003821
  have hBridge2 : q11EdgeS000G010082P08AtanP3 = N3.frac (29087045009903725859497407085436807677212880129254072483853569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89845883fb08e8a4
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29087045009903725859497407085436807677212880129254072483853569 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8945393933621951927065995009990477675985420814042065983637189209605062975660989441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP3 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (8945393933621951927065995009990477675985420814042065983637189209605062975660989441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8945393933621951927065995009990477675985420814042065983637189209605062975660989441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8945393933621951927065995009990477675985420814042065983637189209605062975660989441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP3 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 3 q11EdgeS000G010082P08AtanP3 q11EdgeS000G010082P08AtanP4 q11EdgeS000G010082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1fe618d52fa9cd4 : q11EdgeS000G010082P08AtanP5 = N3.frac (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP5_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP5 = N3.frac (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1fe618d52fa9cd4
  have hBridge2 : q11EdgeS000G010082P08AtanP4 = N3.frac (8945393933621951927065995009990477675985420814042065983637189209605062975660989441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0e4b5a696003821
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8945393933621951927065995009990477675985420814042065983637189209605062975660989441 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP4 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP4 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 4 q11EdgeS000G010082P08AtanP4 q11EdgeS000G010082P08AtanP5 q11EdgeS000G010082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99f5af308ca3e04c : q11EdgeS000G010082P08AtanP6 = N3.frac (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanP6_exact : (q11EdgeS000G010082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P08AtanP6 = N3.frac (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_99f5af308ca3e04c
  have hBridge2 : q11EdgeS000G010082P08AtanP5 = N3.frac (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1fe618d52fa9cd4
  have hBridge3 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17536783233 : Int) * (17536783233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (307538766161229932289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P08AtanDown ^ 2) = (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanDown) := pow_two q11EdgeS000G010082P08AtanDown
  have hBridge10 : (q11EdgeS000G010082P08AtanDown ^ 2) = N3.frac (307538766161229932289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2751055413172246264377496775659492618118280745375107923897530920169950613093974459021571988591173960449 : Int) * (307538766161229932289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P08AtanP5 * (q11EdgeS000G010082P08AtanDown ^ 2)) = N3.frac (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P08AtanP5 * (q11EdgeS000G010082P08AtanDown ^ 2)) = q11EdgeS000G010082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P08AtanDown ^ 2) 5 q11EdgeS000G010082P08AtanP5 q11EdgeS000G010082P08AtanP6 q11EdgeS000G010082P08AtanP5_exact hBridge19
def q11EdgeS000G010082P08AtanSeries : QI := ⟨((273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Rat) / (5005 * 2 ^ 520)), ((273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082P08AtanShifted : QI := ⟨((273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Rat) / (5005 * 2 ^ 520)), ((273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082P08AtanPositive : QI := ⟨((509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G010082P08AtanValue : QI := ⟨((1709573529779 : Rat) / 1099511627776), ((1709573529781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f187378deb2205cb : q11EdgeS000G010082P08AtanSeries.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc8d4c29ef143338 : q11EdgeS000G010082P08AtanSeries.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanSeries_exact : atser q11EdgeS000G010082P08AtanRatio = q11EdgeS000G010082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P08AtanRatio q11EdgeS000G010082P08AtanDown q11EdgeS000G010082P08AtanUp q11EdgeS000G010082P08AtanH0 q11EdgeS000G010082P08AtanP6 q11EdgeS000G010082P08AtanSeries
    q11EdgeS000G010082P08AtanDown_exact q11EdgeS000G010082P08AtanUp_exact q11EdgeS000G010082P08AtanH0_exact q11EdgeS000G010082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08AtanDown = N3.frac (17536783233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P08AtanUp = N3.frac (8768391617) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P08AtanH0 = N3.frac (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68977944a07b987c
  have hBridge7 : q11EdgeS000G010082P08AtanP6 = N3.frac (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_99f5af308ca3e04c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17536783233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17536783233 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17536783233 : Int) * (994081913913560583692836784644623317051156054268807764503233807452051435885050525180871995599802373962136672232800201709277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (17432999040147878655434233347161462050063556495767666079440523208803886072282528565349760304753864049812794170466587249974266834152541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) = N3.frac (17432999040147878655434233347161462050063556495767666079440523208803886072282528565349760304753864049812794170466587249974266834152541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17536783233 : Int) * (846056187408165239583813300454916193837101120613526637202189670111977397065149348884627355573439175198712324080212234037761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) = N3.frac (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat)) = N3.frac (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17432999040147878655434233347161462050063556495767666079440523208803886072282528565349760304753864049812794170466587249974266834152541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) - ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat))) = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17432999040147878655434233347161462050063556495767666079440523208803886072282528565349760304753864049812794170466587249974266834152541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14837103961515417900826844985620165580502652865300804604286233837705526449327094510160800260673417227770127728120328052954878993661313 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273977634488373632665335991171354990820625758662566547513330553300750307356401076035626421010622998061088813641616803161928383775668859941721203197585863917313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) + ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat))) = N3.frac (273977634488373632665335991171354990820625758662566547513330553300750307356401076035626421010622998061088813641616803161928383775668859941721203197585863917313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8768391617 : Int) * 1099511627776 - (17536783233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P08AtanUp - q11EdgeS000G010082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((273977634488373632665335991171354990820625758662566547513330553300750307356401076035626421010622998061088813641616803161928383775668859941721203197585863917313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) + ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P08AtanUp - q11EdgeS000G010082P08AtanDown)) = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P08AtanSeries.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f187378deb2205cb
  have hBridge52 : q11EdgeS000G010082P08AtanSeries.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8d4c29ef143338
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) - ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat))) = q11EdgeS000G010082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanH0) + ((q11EdgeS000G010082P08AtanDown * q11EdgeS000G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P08AtanUp - q11EdgeS000G010082P08AtanDown)) = q11EdgeS000G010082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d9193347529bdd34 : q11EdgeS000G010082P08AtanShifted.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e917ab7c7365442 : q11EdgeS000G010082P08AtanShifted.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanShifted_exact : atanS q11EdgeS000G010082P08AtanReduced = q11EdgeS000G010082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P08AtanReduced q11EdgeS000G010082P08AtanRatio q11EdgeS000G010082P08AtanIndex q11EdgeS000G010082P08AtanSeries q11EdgeS000G010082P08AtanShifted
    q11EdgeS000G010082P08AtanIndex_exact q11EdgeS000G010082P08AtanRatio_exact q11EdgeS000G010082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08AtanSeries.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f187378deb2205cb
  have hBridge5 : q11EdgeS000G010082P08AtanSeries.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc8d4c29ef143338
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P08AtanSeries.lo) = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P08AtanSeries.hi) = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P08AtanShifted.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9193347529bdd34
  have hBridge17 : q11EdgeS000G010082P08AtanShifted.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e917ab7c7365442
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P08AtanSeries.lo) = q11EdgeS000G010082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P08AtanSeries.hi) = q11EdgeS000G010082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0600ad620389941c : q11EdgeS000G010082P08AtanPositive.lo = N3.frac (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67f587d8b6bed57b : q11EdgeS000G010082P08AtanPositive.hi = N3.frac (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P08AtanPositive_exact : atanP q11EdgeS000G010082P08AtanMagnitude = q11EdgeS000G010082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P08AtanMagnitude q11EdgeS000G010082P08AtanReduced q11EdgeS000G010082P08AtanShifted q11EdgeS000G010082P08AtanPositive
    q11EdgeS000G010082P08AtanReduced_exact q11EdgeS000G010082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08AtanMagnitude = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (5781545914873497630671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5689332504023497630670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P08AtanShifted.lo = N3.frac (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9193347529bdd34
  have hBridge24 : q11EdgeS000G010082P08AtanShifted.hi = N3.frac (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e917ab7c7365442
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (273977634503997984159667532289419884955740556022838281217368733910800387939326061588419347939325130106921590957271736952191023923260577059996041065543846248193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P08AtanShifted.hi) = N3.frac (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (273977634488373632665324566601304623948842121991927619985833566258044025736855775635571387755257016198315989825416084630663000777318207289120427940760744706303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P08AtanShifted.lo) = N3.frac (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P08AtanPositive.lo = N3.frac (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0600ad620389941c
  have hBridge46 : q11EdgeS000G010082P08AtanPositive.hi = N3.frac (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f587d8b6bed57b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P08AtanShifted.hi) = q11EdgeS000G010082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P08AtanShifted.lo) = q11EdgeS000G010082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P08AtanValue_exact : atanI q11EdgeS000G010082P08AtanArgument = q11EdgeS000G010082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P08AtanArgument q11EdgeS000G010082P08AtanMagnitude q11EdgeS000G010082P08AtanPositive q11EdgeS000G010082P08AtanValue
    q11EdgeS000G010082P08AtanMagnitude_exact q11EdgeS000G010082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08AtanArgument = N3.frac (5781545914873497630671) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (5781545914873497630671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781545914873497630671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P08AtanPositive.lo = N3.frac (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0600ad620389941c
  have hBridge10 : q11EdgeS000G010082P08AtanPositive.hi = N3.frac (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f587d8b6bed57b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1709573529779 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84967038983054567091100510151817739946101093445431488974897017346040789330386848297678107652032908527131872723740085178403539785444123376160386262578395128901416527748661248 rfl
  have hInt13 : (509471468633198120182877323847285591886585456888006620815448917398523666719245577169124691795136440327459212570952950436641451269763724482210006880172277705867028621950249923 : Int) * 1099511627776 < ((1709573529779 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242699360867349234097219778500624935190784775363479296452380448600382203689721074646137228589790097603671884357428677929619107594799004468477799349118142471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P08AtanPositive.lo) = N3.frac (1709573529779) 1099511627776 := root129_rdn_cert (1709573529779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1709573529781 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84967040784659241025499011688105330534605911158311828848840076349509978849928746614114646882554329361059464619371022653635985309846923418793427894137839807319828135344603135 rfl
  have hInt17 : (509471468633496131039128825815869643306141301534067880921776336237898198868322392011080011567214597471257833341133311277261138221252758639144079412819020641955492071981388861 : Int) * 1099511627776 ≤ (1709573529781 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 242699359065744560162821276964337344602279957650598956578437389596913014170179176329700689359268676769744292461797740454386662070396204425844757717558697792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G010082P08AtanPositive.hi) = N3.frac (1709573529781) 1099511627776 := root129_rup_cert (1709573529781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P08AtanValue.lo = N3.frac (1709573529779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P08AtanValue.hi = N3.frac (1709573529781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709573529779 : Int) * 1099511627776 = (1709573529779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P08AtanPositive.lo) = q11EdgeS000G010082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709573529781 : Int) * 1099511627776 = (1709573529781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P08AtanPositive.hi) = q11EdgeS000G010082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P08 : EV := ⟨⟨((-65940793679 : Rat) / 68719476736), ((-527526348441 : Rat) / 549755813888)⟩, ⟨((319508214285 : Rat) / 2199023255552), ((19969263607 : Rat) / 137438953472)⟩, ⟨((1709573529779 : Rat) / 1099511627776), ((1709573529781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P08AtU_exact : edge q11EdgeS000G010082P08U q11EdgeS000G010082Y = q11EdgeS000G010082P08 := by
  refine q11Edge082_exact q11EdgeS000G010082P08U q11EdgeS000G010082Y q11EdgeS000G010082P08LogArgument q11EdgeS000G010082P08AtanArgument q11EdgeS000G010082P08LogValue q11EdgeS000G010082P08AtanValue q11EdgeS000G010082P08
    q11EdgeS000G010082P08LogArgument_exact q11EdgeS000G010082P08AtanArgument_exact q11EdgeS000G010082P08LogValue_exact q11EdgeS000G010082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P08U = N3.frac (5781545914873497630671) (5000324300190331645000) := rfl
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
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (5781545914873497630671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781545914873497630671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P08LogValue.lo = N3.frac (319508214285) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082P08LogValue.hi = N3.frac (19969263607) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319508214285 : Int) * (2199023255552 : Int) = (319508214285 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) = N3.frac (319508214285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19969263607 : Int) * (137438953472 : Int) = (19969263607 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) = N3.frac (19969263607) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P08AtanValue.lo = N3.frac (1709573529779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P08AtanValue.hi = N3.frac (1709573529781) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319508214285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879515041267 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879515041267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781545914873497630671 : Int) * (-1879515041267 : Int) * (10995829421420319227222467543040000 : Int) = (-10866502508780517168395231289900157 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10866502508780517168395231289900157) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1709573529779 : Int) * (8590491735484624396267552768 : Int) = (246321259812180682347109375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.lo) = N3.frac (246321259812180682347109375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10866502508780517168395231289900157 : Int) * 8590491735484624396267552768 + (246321259812180682347109375 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-10551211296220925894990931289900157 : Int) * 10995829421420319227222467543040000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.lo)) = N3.frac (-10551211296220925894990931289900157) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19969263607 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117469689865 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117469689865) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137447867767753990340280844288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781545914873497630671 : Int) * (-117469689865 : Int) * (137447867767753990340280844288000 : Int) = (-135831281112089491476546936369883 : Int) * 5000324300190331645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) - (1 : Rat))) = N3.frac (-135831281112089491476546936369883) (137447867767753990340280844288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (660807056575740338174427136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1709573529781 : Int) * (660807056575740338174427136 : Int) = (18947789216343757635078125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.hi) = N3.frac (18947789216343757635078125) (660807056575740338174427136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137447867767753990340280844288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (660807056575740338174427136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137447867767753990340280844288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-135831281112089491476546936369883 : Int) * 660807056575740338174427136 + (18947789216343757635078125 : Int) * 137447867767753990340280844288000) * (137447867767753990340280844288000 : Int) = (-131890140955089989888450686369883 : Int) * 137447867767753990340280844288000 * 660807056575740338174427136 := rfl
  have hBridge77 : ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.hi)) = N3.frac (-131890140955089989888450686369883) (137447867767753990340280844288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1055052698864 : Int) * 10995829421420319227222467543040000 ≤ (-10551211296220925894990931289900157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294264694146732505702107518599168 rfl
  have hInt80 : (-10551211296220925894990931289900157 : Int) * 1099511627776 < ((-1055052698864 : Int)+1) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9701564727273586721520360024440831 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.lo))) = N3.frac (-1055052698864) 1099511627776 := root129_rdn_cert (-1055052698864 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137447867767753990340280844288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1055052696882 : Int)-1) * 137447867767753990340280844288000 < (-131890140955089989888450686369883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49738517384240800424072201633791 rfl
  have hInt84 : (-131890140955089989888450686369883 : Int) * 1099511627776 ≤ (-1055052696882 : Int) * 137447867767753990340280844288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87709350383513189916208642654208 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.hi))) = N3.frac (-1055052696882) 1099511627776 := root129_rup_cert (-1055052696882 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P08.g.lo = N3.frac (-65940793679) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1055052698864 : Int) * 68719476736 = (-65940793679 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.lo))) = q11EdgeS000G010082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P08.g.hi = N3.frac (-527526348441) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1055052696882 : Int) * 549755813888 = (-527526348441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P08AtanValue.hi))) = q11EdgeS000G010082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P08.l.lo = N3.frac (319508214285) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319508214285 : Int) * 2199023255552 = (319508214285 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.lo) = q11EdgeS000G010082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P08.l.hi = N3.frac (19969263607) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19969263607 : Int) * 137438953472 = (19969263607 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P08LogValue.hi) = q11EdgeS000G010082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P08.a.lo = N3.frac (1709573529779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709573529779 : Int) * 1099511627776 = (1709573529779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P08AtanValue.lo = q11EdgeS000G010082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P08.a.hi = N3.frac (1709573529781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709573529781 : Int) * 1099511627776 = (1709573529781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P08AtanValue.hi = q11EdgeS000G010082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P08_exact : edge (q11EdgeS000G010082X - pinnedEdge 8) q11EdgeS000G010082Y = q11EdgeS000G010082P08 := by
  rw [q11EdgeS000G010082P08U_exact]
  exact q11EdgeS000G010082P08AtU_exact

end Li2Lean.P0.Q11Data
end
