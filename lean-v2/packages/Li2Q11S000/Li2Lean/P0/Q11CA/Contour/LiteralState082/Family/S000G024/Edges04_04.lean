/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G024.Coordinates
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
def q11EdgeS000G024082P04U : Rat := ((8280410270305349369971 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082P04LogArgument : Rat := ((68611498962928216643907534242081686636540841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082P04AtanArgument : Rat := ((8280410270305349369971 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082P04U_exact : q11EdgeS000G024082X - pinnedEdge 4 = q11EdgeS000G024082P04U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 32 - (24 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (8280410270305349369971 : Int) * 5001765973888747645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G024082X - pinnedEdge 4) = N3.frac (8280410270305349369971) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082P04U = N3.frac (8280410270305349369971) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8280410270305349369971 : Int) * 5001765973888747645000 = (8280410270305349369971 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X - pinnedEdge 4) = q11EdgeS000G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082P04LogArgument_exact : q11EdgeS000G024082P04U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082P04LogArgument := by
  have hBridge1 : q11EdgeS000G024082P04U = N3.frac (8280410270305349369971) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8280410270305349369971 : Int) * (8280410270305349369971 : Int) * (25017662857551252188479639546493046025000000 : Int) = (68565194244578309018185034242081686636540841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082P04U * q11EdgeS000G024082P04U) = N3.frac (68565194244578309018185034242081686636540841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04U ^ 2) = (q11EdgeS000G024082P04U * q11EdgeS000G024082P04U) := pow_two q11EdgeS000G024082P04U
  have hBridge8 : (q11EdgeS000G024082P04U ^ 2) = N3.frac (68565194244578309018185034242081686636540841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt10 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43037062330000000 : Int) * (43037062330000000 : Int) * (1000706514302050087539185581859721841 : Int) = (1852188733996305028900000000000000 : Int) * 1000353194777749529 * 1000353194777749529 := rfl
  have hBridge14 : (q11EdgeS000G024082Y * q11EdgeS000G024082Y) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G024082Y ^ 2) = (q11EdgeS000G024082Y * q11EdgeS000G024082Y) := pow_two q11EdgeS000G024082Y
  have hBridge16 : (q11EdgeS000G024082Y ^ 2) = N3.frac (1852188733996305028900000000000000) (1000706514302050087539185581859721841) := hBridge15.trans hBridge14
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000706514302050087539185581859721841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68565194244578309018185034242081686636540841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082P04U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082P04LogArgument = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 = (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082P04U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082P04AtanArgument_exact : q11EdgeS000G024082P04U / q11EdgeS000G024082Y = q11EdgeS000G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G024082P04U = N3.frac (8280410270305349369971) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8280410270305349369971 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (8280410270305349369971 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082P04U / q11EdgeS000G024082Y) = N3.frac (8280410270305349369971) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082P04AtanArgument = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8280410270305349369971 : Int) * 215185311650000000000 = (8280410270305349369971 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082P04U / q11EdgeS000G024082Y) = q11EdgeS000G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082P04LogK : Int := 2
def q11EdgeS000G024082P04LogDown : Rat := ((376929398533 : Rat) / 549755813888)
def q11EdgeS000G024082P04LogUp : Rat := ((753858797067 : Rat) / 1099511627776)
def q11EdgeS000G024082P04LogY : Rat := ((-172826415355 : Rat) / 926685212421)
theorem q11EdgeS000G024082P04LogK_exact : logRed q11EdgeS000G024082P04LogArgument = q11EdgeS000G024082P04LogK := by
  have hBridge1 : q11EdgeS000G024082P04LogArgument = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8487834035957687112949365223995508918379239 : Int) * 68611498962928216643907534242081686636540841 + (23278074353769583194357125901749861405401566 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082P04LogArgument.num = (68611498962928216643907534242081686636540841 : Int) ∧ q11EdgeS000G024082P04LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-8487834035957687112949365223995508918379239) (23278074353769583194357125901749861405401566) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68611498962928216643907534242081686636540841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68611498962928216643907534242081686636540841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68611498962928216643907534242081686636540841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50035325715102504376959279092986092050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68611498962928216643907534242081686636540841 : Int) * 1 * (50035325715102504376959279092986092050000000 : Int) = (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082P04LogArgument / pow2z (1 : Int)) = N3.frac (68611498962928216643907534242081686636540841) (50035325715102504376959279092986092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50035325715102504376959279092986092050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50035325715102504376959279092986092049999999 rfl
  have hInt41 : (4 : Int) * 50035325715102504376959279092986092050000000 < (68611498962928216643907534242081686636540841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5693194028374632423885486354300691709622522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G024082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68611498962928216643907534242081686636540841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G024082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G024082P04LogDown_exact : rdn (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK) = q11EdgeS000G024082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogArgument = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68611498962928216643907534242081686636540841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK) = N3.frac (68611498962928216643907534242081686636540841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753858797066 : Int) * 100070651430205008753918558185972184100000000 ≤ (68611498962928216643907534242081686636540841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95199004586504839931575891139874719213999616 rfl
  have hInt18 : (68611498962928216643907534242081686636540841 : Int) * 1099511627776 < ((753858797066 : Int)+1) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4871646843700168822342667046097464886000383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK)) = N3.frac (753858797066) 1099511627776 := root129_rdn_cert (753858797066 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P04LogDown = N3.frac (376929398533) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753858797066 : Int) * 549755813888 = (376929398533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK)) = q11EdgeS000G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P04LogUp_exact : rup (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK) = q11EdgeS000G024082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogArgument = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100070651430205008753918558185972184100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68611498962928216643907534242081686636540841 : Int) * 1 * (100070651430205008753918558185972184100000000 : Int) = (68611498962928216643907534242081686636540841 : Int) * 25017662857551252188479639546493046025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK) = N3.frac (68611498962928216643907534242081686636540841) (100070651430205008753918558185972184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100070651430205008753918558185972184100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753858797067 : Int)-1) * 100070651430205008753918558185972184100000000 < (68611498962928216643907534242081686636540841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95199004586504839931575891139874719213999615 rfl
  have hInt18 : (68611498962928216643907534242081686636540841 : Int) * 1099511627776 ≤ (753858797067 : Int) * 100070651430205008753918558185972184100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4871646843700168822342667046097464886000384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK)) = N3.frac (753858797067) 1099511627776 := root129_rup_cert (753858797067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082P04LogUp = N3.frac (753858797067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753858797067 : Int) * 1099511627776 = (753858797067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082P04LogArgument / pow2z q11EdgeS000G024082P04LogK)) = q11EdgeS000G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082P04LogY_exact : logCoordinate q11EdgeS000G024082P04LogDown = q11EdgeS000G024082P04LogY := by
  have hBridge1 : q11EdgeS000G024082P04LogDown = N3.frac (376929398533) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376929398533 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172826415355 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082P04LogDown - (1 : Rat)) = N3.frac (-172826415355) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376929398533 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926685212421 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082P04LogDown + (1 : Rat)) = N3.frac (926685212421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172826415355 : Int) * 549755813888 * (926685212421 : Int) = (-172826415355 : Int) * 549755813888 * (926685212421 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082P04LogDown - (1 : Rat)) / (q11EdgeS000G024082P04LogDown + (1 : Rat))) = N3.frac (-172826415355) (926685212421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082P04LogDown = ((q11EdgeS000G024082P04LogDown - (1 : Rat)) / (q11EdgeS000G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082P04LogDown = N3.frac (-172826415355) (926685212421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt23 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172826415355 : Int) * 926685212421 = (-172826415355 : Int) * 926685212421 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082P04LogDown = q11EdgeS000G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082P04LogH0 : Rat := ((367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348 : Rat) / 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823)
def q11EdgeS000G024082P04LogH1 : Rat := ((144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341 : Rat) / 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103)
def q11EdgeS000G024082P04LogH2 : Rat := ((505125931708165834189941301445382579146720302382650879247195296252651808 : Rat) / 2462742084311384009521526580859668866683266332438607056651538656904090915)
def q11EdgeS000G024082P04LogH3 : Rat := ((84217935277887052396063362179266746071735023309 : Rat) / 573567403449507696934292290040037611912025900063)
def q11EdgeS000G024082P04LogH4 : Rat := ((10903502851534706663836 : Rat) / 95416164768861543631249)
def q11EdgeS000G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P04LogP1 : Rat := ((29868969844458979776025 : Rat) / 858745482919753892681241)
def q11EdgeS000G024082P04LogP2 : Rat := ((892155359569199890514403860814999959164800625 : Rat) / 737443804435081324629804372908619786744033300081)
def q11EdgeS000G024082P04LogP3 : Rat := ((26647761531544889628097405272557162649227925249615196836926280015625 : Rat) / 633276535965784459591249692221057708575697056912784671710395654632480521)
def q11EdgeS000G024082P04LogP4 : Rat := ((795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625 : Rat) / 543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561)
def q11EdgeS000G024082P04LogP5 : Rat := ((23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625 : Rat) / 467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201)
def q11EdgeS000G024082P04LogP6 : Rat := ((710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625 : Rat) / 401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441)
theorem q11EdgeS000G024082P04LogH6_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 6 0 = q11EdgeS000G024082P04LogH6 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082P04LogH5_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 5 1 = q11EdgeS000G024082P04LogH5 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858745482919753892681241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH6)) = q11EdgeS000G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 5 0 q11EdgeS000G024082P04LogH6 q11EdgeS000G024082P04LogH5 q11EdgeS000G024082P04LogH6_exact hBridge32
theorem q11EdgeS000G024082P04LogH4_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 4 2 = q11EdgeS000G024082P04LogH4 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH4 = N3.frac (10903502851534706663836) (95416164768861543631249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (1 : Int) * (858745482919753892681241 : Int) = (2715360894950816343275 : Int) * 858745482919753892681241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH5) = N3.frac (2715360894950816343275) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95416164768861543631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 858745482919753892681241 + (2715360894950816343275 : Int) * 9) * (95416164768861543631249 : Int) = (10903502851534706663836 : Int) * 9 * 858745482919753892681241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH5)) = N3.frac (10903502851534706663836) (95416164768861543631249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95416164768861543631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95416164768861543631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10903502851534706663836 : Int) * 95416164768861543631249 = (10903502851534706663836 : Int) * 95416164768861543631249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH5)) = q11EdgeS000G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 4 1 q11EdgeS000G024082P04LogH5 q11EdgeS000G024082P04LogH4 q11EdgeS000G024082P04LogH5_exact hBridge32
theorem q11EdgeS000G024082P04LogH3_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 3 3 = q11EdgeS000G024082P04LogH3 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH3 = N3.frac (84217935277887052396063362179266746071735023309) (573567403449507696934292290040037611912025900063) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH4 = N3.frac (10903502851534706663836) (95416164768861543631249) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95416164768861543631249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81938200492786813847756041434291087416003700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (10903502851534706663836 : Int) * (81938200492786813847756041434291087416003700009 : Int) = (325676397871462649758188677853665522247331900 : Int) * 858745482919753892681241 * 95416164768861543631249 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH4) = N3.frac (325676397871462649758188677853665522247331900) (81938200492786813847756041434291087416003700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81938200492786813847756041434291087416003700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (573567403449507696934292290040037611912025900063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81938200492786813847756041434291087416003700009 + (325676397871462649758188677853665522247331900 : Int) * 7) * (573567403449507696934292290040037611912025900063 : Int) = (84217935277887052396063362179266746071735023309 : Int) * 7 * 81938200492786813847756041434291087416003700009 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH4)) = N3.frac (84217935277887052396063362179266746071735023309) (573567403449507696934292290040037611912025900063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573567403449507696934292290040037611912025900063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573567403449507696934292290040037611912025900063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84217935277887052396063362179266746071735023309 : Int) * 573567403449507696934292290040037611912025900063 = (84217935277887052396063362179266746071735023309 : Int) * 573567403449507696934292290040037611912025900063 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH4)) = q11EdgeS000G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 3 2 q11EdgeS000G024082P04LogH4 q11EdgeS000G024082P04LogH3 q11EdgeS000G024082P04LogH4_exact hBridge32
theorem q11EdgeS000G024082P04LogH2_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 2 4 = q11EdgeS000G024082P04LogH2 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH2 = N3.frac (505125931708165834189941301445382579146720302382650879247195296252651808) (2462742084311384009521526580859668866683266332438607056651538656904090915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH3 = N3.frac (84217935277887052396063362179266746071735023309) (573567403449507696934292290040037611912025900063) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573567403449507696934292290040037611912025900063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (492548416862276801904305316171933773336653266487721411330307731380818183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (84217935277887052396063362179266746071735023309 : Int) * (492548416862276801904305316171933773336653266487721411330307731380818183 : Int) = (2515502969177806457127197054689761162013407178985893583377512974366725 : Int) * 858745482919753892681241 * 573567403449507696934292290040037611912025900063 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH3) = N3.frac (2515502969177806457127197054689761162013407178985893583377512974366725) (492548416862276801904305316171933773336653266487721411330307731380818183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (492548416862276801904305316171933773336653266487721411330307731380818183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2462742084311384009521526580859668866683266332438607056651538656904090915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 492548416862276801904305316171933773336653266487721411330307731380818183 + (2515502969177806457127197054689761162013407178985893583377512974366725 : Int) * 5) * (2462742084311384009521526580859668866683266332438607056651538656904090915 : Int) = (505125931708165834189941301445382579146720302382650879247195296252651808 : Int) * 5 * 492548416862276801904305316171933773336653266487721411330307731380818183 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH3)) = N3.frac (505125931708165834189941301445382579146720302382650879247195296252651808) (2462742084311384009521526580859668866683266332438607056651538656904090915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2462742084311384009521526580859668866683266332438607056651538656904090915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2462742084311384009521526580859668866683266332438607056651538656904090915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505125931708165834189941301445382579146720302382650879247195296252651808 : Int) * 2462742084311384009521526580859668866683266332438607056651538656904090915 = (505125931708165834189941301445382579146720302382650879247195296252651808 : Int) * 2462742084311384009521526580859668866683266332438607056651538656904090915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH3)) = q11EdgeS000G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 2 3 q11EdgeS000G024082P04LogH3 q11EdgeS000G024082P04LogH2 q11EdgeS000G024082P04LogH3_exact hBridge32
theorem q11EdgeS000G024082P04LogH1_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 1 5 = q11EdgeS000G024082P04LogH1 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH1 = N3.frac (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341) (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH2 = N3.frac (505125931708165834189941301445382579146720302382650879247195296252651808) (2462742084311384009521526580859668866683266332438607056651538656904090915) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2462742084311384009521526580859668866683266332438607056651538656904090915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (505125931708165834189941301445382579146720302382650879247195296252651808 : Int) * (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) = (3017518244369090259394058860248460483084326133663431796203094219950350015173510720129630260640 : Int) * 858745482919753892681241 * 2462742084311384009521526580859668866683266332438607056651538656904090915 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH2) = N3.frac (3017518244369090259394058860248460483084326133663431796203094219950350015173510720129630260640) (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 + (3017518244369090259394058860248460483084326133663431796203094219950350015173510720129630260640 : Int) * 3) * (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) = (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341 : Int) * 3 * 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH2)) = N3.frac (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341) (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341 : Int) * 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 = (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341 : Int) * 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH2)) = q11EdgeS000G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 1 4 q11EdgeS000G024082P04LogH2 q11EdgeS000G024082P04LogH1 q11EdgeS000G024082P04LogH2_exact hBridge32
theorem q11EdgeS000G024082P04LogH0_exact : hsum (q11EdgeS000G024082P04LogY ^ 2) 0 6 = q11EdgeS000G024082P04LogH0 := by
  have hBridge1 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt2 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge6 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge8 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082P04LogH0 = N3.frac (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348) (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082P04LogH1 = N3.frac (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341) (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103) := rfl
  have hInt19 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29868969844458979776025 : Int) * (144008760944287804796658351925482393805611174361593356543801534283647847210495988450869028862341 : Int) * (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) = (4301393337982834514372193849781682126767936101594838182594269433787811686953384247054626168491169809828650532737174525 : Int) * 858745482919753892681241 * 422973728099756143611792879195701799967580544683789774242795320191092491585967433192218195805103 := rfl
  have hBridge23 : ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH1) = N3.frac (4301393337982834514372193849781682126767936101594838182594269433787811686953384247054626168491169809828650532737174525) (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 + (4301393337982834514372193849781682126767936101594838182594269433787811686953384247054626168491169809828650532737174525 : Int) * 1) * (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) = (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348 : Int) * 1 * 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH1)) = N3.frac (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348) (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348 : Int) * 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 = (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348 : Int) * 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082P04LogY ^ 2) * q11EdgeS000G024082P04LogH1)) = q11EdgeS000G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 0 5 q11EdgeS000G024082P04LogH1 q11EdgeS000G024082P04LogH0 q11EdgeS000G024082P04LogH1_exact hBridge32
theorem q11EdgeS000G024082P04LogP0_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P04LogP0 := by
  have hBridge1 : q11EdgeS000G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082P04LogP1_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P04LogP1 := by
  have hBridge1 : q11EdgeS000G024082P04LogP1 = N3.frac (29868969844458979776025) (858745482919753892681241) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29868969844458979776025 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 1 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP0 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29868969844458979776025 : Int) * 858745482919753892681241 = (29868969844458979776025 : Int) * 858745482919753892681241 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP0 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 0 q11EdgeS000G024082P04LogP0 q11EdgeS000G024082P04LogP1 q11EdgeS000G024082P04LogP0_exact hBridge19
theorem q11EdgeS000G024082P04LogP2_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P04LogP2 := by
  have hBridge1 : q11EdgeS000G024082P04LogP2 = N3.frac (892155359569199890514403860814999959164800625) (737443804435081324629804372908619786744033300081) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP1 = N3.frac (29868969844458979776025) (858745482919753892681241) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737443804435081324629804372908619786744033300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29868969844458979776025 : Int) * (29868969844458979776025 : Int) * (737443804435081324629804372908619786744033300081 : Int) = (892155359569199890514403860814999959164800625 : Int) * 858745482919753892681241 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP1 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (892155359569199890514403860814999959164800625) (737443804435081324629804372908619786744033300081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737443804435081324629804372908619786744033300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737443804435081324629804372908619786744033300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (892155359569199890514403860814999959164800625 : Int) * 737443804435081324629804372908619786744033300081 = (892155359569199890514403860814999959164800625 : Int) * 737443804435081324629804372908619786744033300081 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP1 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 1 q11EdgeS000G024082P04LogP1 q11EdgeS000G024082P04LogP2 q11EdgeS000G024082P04LogP1_exact hBridge19
theorem q11EdgeS000G024082P04LogP3_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P04LogP3 := by
  have hBridge1 : q11EdgeS000G024082P04LogP3 = N3.frac (26647761531544889628097405272557162649227925249615196836926280015625) (633276535965784459591249692221057708575697056912784671710395654632480521) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP2 = N3.frac (892155359569199890514403860814999959164800625) (737443804435081324629804372908619786744033300081) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (737443804435081324629804372908619786744033300081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633276535965784459591249692221057708575697056912784671710395654632480521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (892155359569199890514403860814999959164800625 : Int) * (29868969844458979776025 : Int) * (633276535965784459591249692221057708575697056912784671710395654632480521 : Int) = (26647761531544889628097405272557162649227925249615196836926280015625 : Int) * 737443804435081324629804372908619786744033300081 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP2 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (26647761531544889628097405272557162649227925249615196836926280015625) (633276535965784459591249692221057708575697056912784671710395654632480521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633276535965784459591249692221057708575697056912784671710395654632480521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633276535965784459591249692221057708575697056912784671710395654632480521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26647761531544889628097405272557162649227925249615196836926280015625 : Int) * 633276535965784459591249692221057708575697056912784671710395654632480521 = (26647761531544889628097405272557162649227925249615196836926280015625 : Int) * 633276535965784459591249692221057708575697056912784671710395654632480521 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP2 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 2 q11EdgeS000G024082P04LogP2 q11EdgeS000G024082P04LogP3 q11EdgeS000G024082P04LogP2_exact hBridge19
theorem q11EdgeS000G024082P04LogP4_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P04LogP4 := by
  have hBridge1 : q11EdgeS000G024082P04LogP4 = N3.frac (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625) (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP3 = N3.frac (26647761531544889628097405272557162649227925249615196836926280015625) (633276535965784459591249692221057708575697056912784671710395654632480521) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (633276535965784459591249692221057708575697056912784671710395654632480521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26647761531544889628097405272557162649227925249615196836926280015625 : Int) * (29868969844458979776025 : Int) * (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 : Int) = (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625 : Int) * 633276535965784459591249692221057708575697056912784671710395654632480521 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP3 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625) (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625 : Int) * 543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 = (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625 : Int) * 543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP3 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 3 q11EdgeS000G024082P04LogP3 q11EdgeS000G024082P04LogP4 q11EdgeS000G024082P04LogP3_exact hBridge19
theorem q11EdgeS000G024082P04LogP5_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P04LogP5 := by
  have hBridge1 : q11EdgeS000G024082P04LogP5 = N3.frac (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625) (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP4 = N3.frac (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625) (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (795941185608048346653265857594393984554873989755194615696519068699451686263507996000390625 : Int) * (29868969844458979776025 : Int) * (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 : Int) = (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625 : Int) * 543823364699686470358019416108759457101174986022015424026451125959976060610529556961423394606561 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP4 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625) (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625 : Int) * 467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 = (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625 : Int) * 467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP4 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 4 q11EdgeS000G024082P04LogP4 q11EdgeS000G024082P04LogP5 q11EdgeS000G024082P04LogP4_exact hBridge19
theorem q11EdgeS000G024082P04LogP6_exact : (q11EdgeS000G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P04LogP6 := by
  have hBridge1 : q11EdgeS000G024082P04LogP6 = N3.frac (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625) (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441) := rfl
  have hBridge2 : q11EdgeS000G024082P04LogP5 = N3.frac (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625) (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201) := rfl
  have hBridge3 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hInt4 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge8 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge10 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge9.trans hBridge8
  have hInt11 : (467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23773943270889723776979911208186039829777987459544476291730434488047560987863485293190073659480368384875009765625 : Int) * (29868969844458979776025 : Int) * (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 : Int) = (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625 : Int) * 467005857942077699850022911134585306541173347147779030398884985496924898406124228141546496110170053270595323250580222201 * 858745482919753892681241 := rfl
  have hBridge15 : (q11EdgeS000G024082P04LogP5 * (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625) (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625 : Int) * 401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 = (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625 : Int) * 401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 := rfl
  have hBridge19 : (q11EdgeS000G024082P04LogP5 * (q11EdgeS000G024082P04LogY ^ 2)) = q11EdgeS000G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04LogY ^ 2) 5 q11EdgeS000G024082P04LogP5 q11EdgeS000G024082P04LogP6 q11EdgeS000G024082P04LogP5_exact hBridge19
def q11EdgeS000G024082P04LogPositive : QI := ⟨((1109273151063 : Rat) / 1099511627776), ((554636576285 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P04LogPositive_exact : logPos q11EdgeS000G024082P04LogArgument q11EdgeS000G024082P04LogK = q11EdgeS000G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082P04LogArgument q11EdgeS000G024082P04LogK q11EdgeS000G024082P04LogDown q11EdgeS000G024082P04LogUp q11EdgeS000G024082P04LogY q11EdgeS000G024082P04LogH0 q11EdgeS000G024082P04LogP6 q11EdgeS000G024082P04LogPositive
    q11EdgeS000G024082P04LogDown_exact q11EdgeS000G024082P04LogUp_exact q11EdgeS000G024082P04LogY_exact q11EdgeS000G024082P04LogH0_exact q11EdgeS000G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04LogDown = N3.frac (376929398533) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082P04LogUp = N3.frac (753858797067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P04LogY = N3.frac (-172826415355) (926685212421) := rfl
  have hBridge7 : q11EdgeS000G024082P04LogH0 = N3.frac (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348) (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823) := rfl
  have hBridge8 : q11EdgeS000G024082P04LogP6 = N3.frac (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625) (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376929398533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376929398532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926685212421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926685212420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172826415355 : Int) * 1 < (0 : Int) * 926685212421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172826415354 rfl
  have hBridge16 : q11EdgeS000G024082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082P04LogY) = N3.frac (172826415355) (926685212421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172826415355) (926685212421))
  have hInt18 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172826415355 : Int) * (367528171737376601064390013621125809436569428327645195159504813709173843780605561690479678698623433464736124172077347348 : Int) * (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) = (-63518576463347620433612403593798796744395126546448511527706614410223576899128820298141916899955239378712692141636295125952055728540 : Int) * 926685212421 * 363226778399393766550017819771344127309801492226050356976910544275386032093652177443425052530132263654907473639340172823 := rfl
  have hBridge22 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0) = N3.frac (-63518576463347620433612403593798796744395126546448511527706614410223576899128820298141916899955239378712692141636295125952055728540) (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63518576463347620433612403593798796744395126546448511527706614410223576899128820298141916899955239378712692141636295125952055728540 : Int) * (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) = (-127037152926695240867224807187597593488790253092897023055413228820447153798257640596283833799910478757425384283272590251904111457080 : Int) * 1 * 336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) = N3.frac (-127037152926695240867224807187597593488790253092897023055413228820447153798257640596283833799910478757425384283272590251904111457080) (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371637069371746607432409546007391036619542138647784042543414471973463582328666818319405868991359208297279354518135522147488648561050314617821603726656128661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172826415355 : Int) * (710103194642083641701806770592738786314679216351747362144126276777414534965245297292788918918302109463824203997833055792346250244140625 : Int) * (371637069371746607432409546007391036619542138647784042543414471973463582328666818319405868991359208297279354518135522147488648561050314617821603726656128661 : Int) = (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 926685212421 * 401039171004823498186327865207097969064552088343466101788635473682780693718695217792938280211308899497490101125831054670497725116143077444431441 := rfl
  have hBridge32 : ((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) = N3.frac (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875) (371637069371746607432409546007391036619542138647784042543414471973463582328666818319405868991359208297279354518135522147488648561050314617821603726656128661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926685212421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172826415355 : Int) * (-172826415355 : Int) * (858745482919753892681241 : Int) = (29868969844458979776025 : Int) * 926685212421 * 926685212421 := rfl
  have hBridge37 : (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) = N3.frac (29868969844458979776025) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082P04LogY ^ 2) = (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogY) := pow_two q11EdgeS000G024082P04LogY
  have hBridge39 : (q11EdgeS000G024082P04LogY ^ 2) = N3.frac (29868969844458979776025) (858745482919753892681241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858745482919753892681241 - (29868969844458979776025 : Int) * 1) * (858745482919753892681241 : Int) = (828876513075294912905216 : Int) * 1 * 858745482919753892681241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2)) = N3.frac (828876513075294912905216) (858745482919753892681241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371637069371746607432409546007391036619542138647784042543414471973463582328666818319405868991359208297279354518135522147488648561050314617821603726656128661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858745482919753892681241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358710752274384831881851009895157511405175809343576403188137481385812824730357985918292222923665399151829971667354457473633280921832798133145484578978267136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828876513075294912905216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 858745482919753892681241 * (358710752274384831881851009895157511405175809343576403188137481385812824730357985918292222923665399151829971667354457473633280921832798133145484578978267136 : Int) = (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 371637069371746607432409546007391036619542138647784042543414471973463582328666818319405868991359208297279354518135522147488648561050314617821603726656128661 * (828876513075294912905216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))) = N3.frac (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875) (358710752274384831881851009895157511405175809343576403188137481385812824730357985918292222923665399151829971667354457473633280921832798133145484578978267136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358710752274384831881851009895157511405175809343576403188137481385812824730357985918292222923665399151829971667354457473633280921832798133145484578978267136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * (179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 : Int) = (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 1 * 358710752274384831881851009895157511405175809343576403188137481385812824730357985918292222923665399151829971667354457473633280921832798133145484578978267136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2)))) = N3.frac (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875) (179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G024082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G024082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753858797067 : Int) * 549755813888 - (376929398533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753858797066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376929398533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753858797066 : Int) = (1 : Int) * 1099511627776 * (376929398533 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) / q11EdgeS000G024082P04LogDown) = N3.frac (1) (753858797066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127037152926695240867224807187597593488790253092897023055413228820447153798257640596283833799910478757425384283272590251904111457080 : Int) * 179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 - (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483) * (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) = (-473841506429086790165657438083477073682921021391854755036545585822975946866258872015361756894231813605446732005011756529720014724085905081174306080569659885 : Int) * 336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 * 179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) = N3.frac (-473841506429086790165657438083477073682921021391854755036545585822975946866258872015361756894231813605446732005011756529720014724085905081174306080569659885) (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-473841506429086790165657438083477073682921021391854755036545585822975946866258872015361756894231813605446732005011756529720014724085905081174306080569659885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) * (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Int) = (603978118705559281933065969915050854672600000543226630678874954277565824685627315986945934477531360011447220324932301143450623544188411405597180399330897533227085931921967 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogK : Rat) * L2.lo)) = N3.frac (603978118705559281933065969915050854672600000543226630678874954277565824685627315986945934477531360011447220324932301143450623544188411405597180399330897533227085931921967) (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127037152926695240867224807187597593488790253092897023055413228820447153798257640596283833799910478757425384283272590251904111457080 : Int) * 179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 + (122724589662125158023407455988411873030639339978792997389946371283903135302917654239383994747315897681567558226831747220316921674670617811279296875 : Int) * 336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483) * (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) = (-473841504710942534895905225755772689845154798962903995333443622363726748891614977774514597542855887143024164463065941354075553639649001635785656722659503635 : Int) * 336596884298037706933026547636143326264774263098840255204991227114150830672482391419849529513678700248273510048572405994760606234483 * 179355376137192415940925504947578755702587904671788201594068740692906412365178992959146111461832699575914985833677228736816640460916399066572742289489133568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) = N3.frac (-473841504710942534895905225755772689845154798962903995333443622363726748891614977774514597542855887143024164463065941354075553639649001635785656722659503635) (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753858797066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-473841504710942534895905225755772689845154798962903995333443622363726748891614977774514597542855887143024164463065941354075553639649001635785656722659503635 : Int) * 753858797066 + (1 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) * (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) = (-473841504709277120049190331571546176775129429971559000815493137038324690668536619183929521059712575448877587666910665033423302414417669749688230324936404499 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 * 753858797066 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) / q11EdgeS000G024082P04LogDown)) = N3.frac (-473841504709277120049190331571546176775129429971559000815493137038324690668536619183929521059712575448877587666910665033423302414417669749688230324936404499) (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-473841504709277120049190331571546176775129429971559000815493137038324690668536619183929521059712575448877587666910665033423302414417669749688230324936404499 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976) * (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Int) = (603978119525628437682853339537210617403658382810969673052955936223584182448936420525450022692230029472696185539931857346510545815602079338966582675411069582240232519318993 : Int) * 1255487632960346911586478534633051289918115332702517411158481184850344886556252950714022780232828897031404900835740601157716483226414793466009196026423934976 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) / q11EdgeS000G024082P04LogDown)) + ((q11EdgeS000G024082P04LogK : Rat) * L2.hi)) = N3.frac (603978119525628437682853339537210617403658382810969673052955936223584182448936420525450022692230029472696185539931857346510545815602079338966582675411069582240232519318993) (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109273151063 : Int) * 598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 ≤ (603978118705559281933065969915050854672600000543226630678874954277565824685627315986945934477531360011447220324932301143450623544188411405597180399330897533227085931921967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334393140307880141624366245358208736793894108010960412689773506880635318998523625734783077690688926518324815297968298776536396081746053794087310774632299260551856381755392 rfl
  have hInt115 : (603978118705559281933065969915050854672600000543226630678874954277565824685627315986945934477531360011447220324932301143450623544188411405597180399330897533227085931921967 : Int) * 1099511627776 < ((1109273151063 : Int)+1) * 598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264270014752099731835677916740223465506232603215749626047752998041442282699518743494544496196577660277198304073322194786980451159853407506766988783255700739448143618244607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogK : Rat) * L2.lo))) = N3.frac (1109273151063) 1099511627776 := root129_rdn_cert (1109273151063 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109273152570 : Int)-1) * 598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 < (603978119525628437682853339537210617403658382810969673052955936223584182448936420525450022692230029472696185539931857346510545815602079338966582675411069582240232519318993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423253947316971249944112926275253271298473779009966045485969800546087221118294867341488632146439910000270894078498120830241752306682739592581494883886357993155360423149567 rfl
  have hInt119 : (603978119525628437682853339537210617403658382810969673052955936223584182448936420525450022692230029472696185539931857346510545815602079338966582675411069582240232519318993 : Int) * 1099511627776 ≤ (1109273152570 : Int) * 598663155059979873460044162098432202300126711226710038737526504922077601698042369229327573887266586795523119371290493563516847241599461300854299557888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175409207743008623515931235823178931001652932216743993251556704375990380579747501887838941740826676795252225292792372733275094934916721708272804674001642006844639576850432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) / q11EdgeS000G024082P04LogDown)) + ((q11EdgeS000G024082P04LogK : Rat) * L2.hi))) = N3.frac (1109273152570) 1099511627776 := root129_rup_cert (1109273152570 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082P04LogPositive.lo = N3.frac (1109273151063) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G024082P04LogPositive.hi = N3.frac (554636576285) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109273151063 : Int) * 1099511627776 = (1109273151063 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogK : Rat) * L2.lo))) = q11EdgeS000G024082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109273152570 : Int) * 549755813888 = (554636576285 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082P04LogY * q11EdgeS000G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082P04LogY) * q11EdgeS000G024082P04LogP6) / ((1 : Rat) - (q11EdgeS000G024082P04LogY ^ 2))))) + ((q11EdgeS000G024082P04LogUp - q11EdgeS000G024082P04LogDown) / q11EdgeS000G024082P04LogDown)) + ((q11EdgeS000G024082P04LogK : Rat) * L2.hi))) = q11EdgeS000G024082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082P04LogValue : QI := ⟨((1109273151063 : Rat) / 1099511627776), ((554636576285 : Rat) / 549755813888)⟩
theorem q11EdgeS000G024082P04LogValue_exact : logI q11EdgeS000G024082P04LogArgument = q11EdgeS000G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082P04LogArgument q11EdgeS000G024082P04LogK q11EdgeS000G024082P04LogPositive q11EdgeS000G024082P04LogValue q11EdgeS000G024082P04LogK_exact q11EdgeS000G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04LogArgument = N3.frac (68611498962928216643907534242081686636540841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (68611498962928216643907534242081686636540841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68611498962928216643907534242081686636540840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P04LogPositive.lo = N3.frac (1109273151063) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082P04LogPositive.hi = N3.frac (554636576285) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G024082P04LogValue.lo = N3.frac (1109273151063) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082P04LogValue.hi = N3.frac (554636576285) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109273151063 : Int) * 1099511627776 = (1109273151063 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082P04LogPositive.lo = q11EdgeS000G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554636576285 : Int) * 549755813888 = (554636576285 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G024082P04LogPositive.hi = q11EdgeS000G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082P04AtanMagnitude : Rat := ((8280410270305349369971 : Rat) / 215185311650000000000)
def q11EdgeS000G024082P04AtanReduced : Rat := ((215185311650000000000 : Rat) / 8280410270305349369971)
def q11EdgeS000G024082P04AtanRatio : Rat := ((215185311650000000000 : Rat) / 8280410270305349369971)
def q11EdgeS000G024082P04AtanDown : Rat := ((14286656371 : Rat) / 549755813888)
def q11EdgeS000G024082P04AtanUp : Rat := ((28573312743 : Rat) / 1099511627776)
def q11EdgeS000G024082P04AtanIndex : Nat := 0
theorem q11EdgeS000G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082P04AtanArgument = q11EdgeS000G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082P04AtanArgument = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (8280410270305349369971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280410270305349369971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082P04AtanMagnitude = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280410270305349369971 : Int) * 215185311650000000000 = (8280410270305349369971 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082P04AtanArgument = q11EdgeS000G024082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082P04AtanMagnitude = q11EdgeS000G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G024082P04AtanMagnitude = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (8280410270305349369971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8065224958655349369970 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (8280410270305349369971 : Int) = (215185311650000000000 : Int) * 1 * (8280410270305349369971 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082P04AtanMagnitude) = N3.frac (215185311650000000000) (8280410270305349369971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082P04AtanReduced = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hInt14 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 8280410270305349369971 = (215185311650000000000 : Int) * 8280410270305349369971 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082P04AtanMagnitude) = q11EdgeS000G024082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082P04AtanIndex_exact : atIdx q11EdgeS000G024082P04AtanReduced = q11EdgeS000G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G024082P04AtanReduced = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8280410270305349369971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8280410270305349369970 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 8280410270305349369971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6558927777105349369970 rfl
  have hBridge13 : q11EdgeS000G024082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082P04AtanIndex]
theorem q11EdgeS000G024082P04AtanRatio_exact : (q11EdgeS000G024082P04AtanReduced - (q11EdgeS000G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082P04AtanReduced * ((q11EdgeS000G024082P04AtanIndex : Rat) / 4)) = q11EdgeS000G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G024082P04AtanReduced = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 8280410270305349369971) * (8280410270305349369971 : Int) = (215185311650000000000 : Int) * 8280410270305349369971 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082P04AtanReduced - ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (8280410270305349369971) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8280410270305349369971 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082P04AtanReduced * ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082P04AtanReduced * ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (8280410270305349369971 : Int) = (215185311650000000000 : Int) * 8280410270305349369971 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P04AtanReduced - ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P04AtanReduced * ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (8280410270305349369971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082P04AtanRatio = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hInt35 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8280410270305349369971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 8280410270305349369971 = (215185311650000000000 : Int) * 8280410270305349369971 := rfl
  have hBridge38 : ((q11EdgeS000G024082P04AtanReduced - ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082P04AtanReduced * ((q11EdgeS000G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082P04AtanDown_exact : rdn q11EdgeS000G024082P04AtanRatio = q11EdgeS000G024082P04AtanDown := by
  have hBridge1 : q11EdgeS000G024082P04AtanRatio = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hInt2 : 0 < (8280410270305349369971 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28573312742 : Int) * 8280410270305349369971 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273853006645953529518 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((28573312742 : Int)+1) * 8280410270305349369971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8006557263659395840452 rfl
  have hBridge5 : (rdn q11EdgeS000G024082P04AtanRatio) = N3.frac (28573312742) 1099511627776 := root129_rdn_cert (28573312742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28573312742 : Int) * 549755813888 = (14286656371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082P04AtanRatio) = q11EdgeS000G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082P04AtanUp_exact : rup q11EdgeS000G024082P04AtanRatio = q11EdgeS000G024082P04AtanUp := by
  have hBridge1 : q11EdgeS000G024082P04AtanRatio = N3.frac (215185311650000000000) (8280410270305349369971) := rfl
  have hInt2 : 0 < (8280410270305349369971 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28573312743 : Int)-1) * 8280410270305349369971 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273853006645953529517 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (28573312743 : Int) * 8280410270305349369971 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006557263659395840453 rfl
  have hBridge5 : (rup q11EdgeS000G024082P04AtanRatio) = N3.frac (28573312743) 1099511627776 := root129_rup_cert (28573312743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082P04AtanUp = N3.frac (28573312743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28573312743 : Int) * 1099511627776 = (28573312743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082P04AtanRatio) = q11EdgeS000G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082P04AtanH0 : Rat := ((8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G024082P04AtanH1 : Rat := ((9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G024082P04AtanH2 : Rat := ((19122416907849189928033498120310700471303052681324966918286742447888749917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G024082P04AtanH3 : Rat := ((9038294027727851062597433013023786621842524854959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G024082P04AtanH4 : Rat := ((3322709026987862916435215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082P04AtanP1 : Rat := ((204108550263034889641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G024082P04AtanP2 : Rat := ((41660300290477839917256414268453049108881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G024082P04AtanP3 : Rat := ((8503223495812123201960085560324868095294418552694467228001721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G024082P04AtanP4 : Rat := ((1735580620292787992987130273691313016118774921437215554341202801323273868193072161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G024082P04AtanP5 : Rat := ((354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G024082P04AtanP6 : Rat := ((72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G024082P04AtanH6_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 6 0 = q11EdgeS000G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082P04AtanH5_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 5 1 = q11EdgeS000G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-204108550263034889641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH6)) = q11EdgeS000G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 5 0 q11EdgeS000G024082P04AtanH6 q11EdgeS000G024082P04AtanH5 q11EdgeS000G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9880c38ba11acfb2 : q11EdgeS000G024082P04AtanH4 = N3.frac (3322709026987862916435215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanH4_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 4 2 = q11EdgeS000G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH4 = N3.frac (3322709026987862916435215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9880c38ba11acfb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-204108550263034889641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-204108550263034889641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH5) = N3.frac (-204108550263034889641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-204108550263034889641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322709026987862916435215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH5)) = N3.frac (3322709026987862916435215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322709026987862916435215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322709026987862916435215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH5)) = q11EdgeS000G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 4 1 q11EdgeS000G024082P04AtanH5 q11EdgeS000G024082P04AtanH4 q11EdgeS000G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba417bd19435e2de : q11EdgeS000G024082P04AtanH3 = N3.frac (9038294027727851062597433013023786621842524854959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanH3_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 3 3 = q11EdgeS000G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH3 = N3.frac (9038294027727851062597433013023786621842524854959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba417bd19435e2de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH4 = N3.frac (3322709026987862916435215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9880c38ba11acfb2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-204108550263034889641 : Int) * (3322709026987862916435215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-678193322444391969695269915459223182651107815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH4) = N3.frac (-678193322444391969695269915459223182651107815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-678193322444391969695269915459223182651107815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038294027727851062597433013023786621842524854959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH4)) = N3.frac (9038294027727851062597433013023786621842524854959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038294027727851062597433013023786621842524854959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038294027727851062597433013023786621842524854959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH4)) = q11EdgeS000G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 3 2 q11EdgeS000G024082P04AtanH4 q11EdgeS000G024082P04AtanH3 q11EdgeS000G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c57fc84479418386 : q11EdgeS000G024082P04AtanH2 = N3.frac (19122416907849189928033498120310700471303052681324966918286742447888749917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanH2_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 2 4 = q11EdgeS000G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH2 = N3.frac (19122416907849189928033498120310700471303052681324966918286742447888749917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c57fc84479418386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH3 = N3.frac (9038294027727851062597433013023786621842524854959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba417bd19435e2de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-204108550263034889641 : Int) * (9038294027727851062597433013023786621842524854959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1844793090850578147129025984242816578284277906268922524754940096579719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH3) = N3.frac (-1844793090850578147129025984242816578284277906268922524754940096579719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1844793090850578147129025984242816578284277906268922524754940096579719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122416907849189928033498120310700471303052681324966918286742447888749917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH3)) = N3.frac (19122416907849189928033498120310700471303052681324966918286742447888749917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122416907849189928033498120310700471303052681324966918286742447888749917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122416907849189928033498120310700471303052681324966918286742447888749917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH3)) = q11EdgeS000G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 2 3 q11EdgeS000G024082P04AtanH3 q11EdgeS000G024082P04AtanH2 q11EdgeS000G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d10e10719b62a140 : q11EdgeS000G024082P04AtanH1 = N3.frac (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanH1_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 1 5 = q11EdgeS000G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH1 = N3.frac (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d10e10719b62a140
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH2 = N3.frac (19122416907849189928033498120310700471303052681324966918286742447888749917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c57fc84479418386
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-204108550263034889641 : Int) * (19122416907849189928033498120310700471303052681324966918286742447888749917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3903048792586444595910825792155882532909088732459456225988197300271552471445297877863542909797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH2) = N3.frac (-3903048792586444595910825792155882532909088732459456225988197300271552471445297877863542909797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3903048792586444595910825792155882532909088732459456225988197300271552471445297877863542909797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH2)) = N3.frac (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH2)) = q11EdgeS000G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 1 4 q11EdgeS000G024082P04AtanH2 q11EdgeS000G024082P04AtanH1 q11EdgeS000G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_303fb9fc6d87c026 : q11EdgeS000G024082P04AtanH0 = N3.frac (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanH0_exact : hsum (-q11EdgeS000G024082P04AtanDown ^ 2) 0 6 = q11EdgeS000G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge8 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (-204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082P04AtanH0 = N3.frac (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_303fb9fc6d87c026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082P04AtanH1 = N3.frac (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d10e10719b62a140
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-204108550263034889641 : Int) * (9633069710928707091209753512590003072022261705493845033183515931741383850952929058671047435261083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1966191893280410986079732776667323907892932966558102326047583292437814928817378658606235706625599498815425058927141203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH1) = N3.frac (-1966191893280410986079732776667323907892932966558102326047583292437814928817378658606235706625599498815425058927141203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1966191893280410986079732776667323907892932966558102326047583292437814928817378658606235706625599498815425058927141203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH1)) = N3.frac (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082P04AtanDown ^ 2)) * q11EdgeS000G024082P04AtanH1)) = q11EdgeS000G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082P04AtanDown ^ 2) 0 5 q11EdgeS000G024082P04AtanH1 q11EdgeS000G024082P04AtanH0 q11EdgeS000G024082P04AtanH1_exact hBridge33
theorem q11EdgeS000G024082P04AtanP0_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_184077f72ed65c66 : q11EdgeS000G024082P04AtanP1 = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP1_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP1 = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_184077f72ed65c66
  have hBridge2 : q11EdgeS000G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP0 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204108550263034889641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (204108550263034889641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP0 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 0 q11EdgeS000G024082P04AtanP0 q11EdgeS000G024082P04AtanP1 q11EdgeS000G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6b8b28adff4e5f2 : q11EdgeS000G024082P04AtanP2 = N3.frac (41660300290477839917256414268453049108881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP2_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP2 = N3.frac (41660300290477839917256414268453049108881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6b8b28adff4e5f2
  have hBridge2 : q11EdgeS000G024082P04AtanP1 = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_184077f72ed65c66
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204108550263034889641 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (41660300290477839917256414268453049108881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP1 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (41660300290477839917256414268453049108881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41660300290477839917256414268453049108881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (41660300290477839917256414268453049108881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP1 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 1 q11EdgeS000G024082P04AtanP1 q11EdgeS000G024082P04AtanP2 q11EdgeS000G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c806fb8a484befa : q11EdgeS000G024082P04AtanP3 = N3.frac (8503223495812123201960085560324868095294418552694467228001721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP3_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP3 = N3.frac (8503223495812123201960085560324868095294418552694467228001721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c806fb8a484befa
  have hBridge2 : q11EdgeS000G024082P04AtanP2 = N3.frac (41660300290477839917256414268453049108881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a6b8b28adff4e5f2
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41660300290477839917256414268453049108881 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8503223495812123201960085560324868095294418552694467228001721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP2 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (8503223495812123201960085560324868095294418552694467228001721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8503223495812123201960085560324868095294418552694467228001721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8503223495812123201960085560324868095294418552694467228001721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP2 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 2 q11EdgeS000G024082P04AtanP2 q11EdgeS000G024082P04AtanP3 q11EdgeS000G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39f0bc6a47588fcc : q11EdgeS000G024082P04AtanP4 = N3.frac (1735580620292787992987130273691313016118774921437215554341202801323273868193072161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP4_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP4 = N3.frac (1735580620292787992987130273691313016118774921437215554341202801323273868193072161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39f0bc6a47588fcc
  have hBridge2 : q11EdgeS000G024082P04AtanP3 = N3.frac (8503223495812123201960085560324868095294418552694467228001721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c806fb8a484befa
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8503223495812123201960085560324868095294418552694467228001721 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1735580620292787992987130273691313016118774921437215554341202801323273868193072161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP3 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (1735580620292787992987130273691313016118774921437215554341202801323273868193072161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1735580620292787992987130273691313016118774921437215554341202801323273868193072161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1735580620292787992987130273691313016118774921437215554341202801323273868193072161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP3 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 3 q11EdgeS000G024082P04AtanP3 q11EdgeS000G024082P04AtanP4 q11EdgeS000G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b321cfa9dd390ae3 : q11EdgeS000G024082P04AtanP5 = N3.frac (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP5_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP5 = N3.frac (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b321cfa9dd390ae3
  have hBridge2 : q11EdgeS000G024082P04AtanP4 = N3.frac (1735580620292787992987130273691313016118774921437215554341202801323273868193072161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39f0bc6a47588fcc
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1735580620292787992987130273691313016118774921437215554341202801323273868193072161 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP4 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP4 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 4 q11EdgeS000G024082P04AtanP4 q11EdgeS000G024082P04AtanP5 q11EdgeS000G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b46bc7eaaf4e21b : q11EdgeS000G024082P04AtanP6 = N3.frac (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanP6_exact : (q11EdgeS000G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G024082P04AtanP6 = N3.frac (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b46bc7eaaf4e21b
  have hBridge2 : q11EdgeS000G024082P04AtanP5 = N3.frac (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b321cfa9dd390ae3
  have hBridge3 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14286656371 : Int) * (14286656371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (204108550263034889641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082P04AtanDown ^ 2) = (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanDown) := pow_two q11EdgeS000G024082P04AtanDown
  have hBridge10 : (q11EdgeS000G024082P04AtanDown ^ 2) = N3.frac (204108550263034889641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354246844272579789627785143667816740789814421886102798442385547480498427795046469512060465949384384201 : Int) * (204108550263034889641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082P04AtanP5 * (q11EdgeS000G024082P04AtanDown ^ 2)) = N3.frac (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082P04AtanP5 * (q11EdgeS000G024082P04AtanDown ^ 2)) = q11EdgeS000G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082P04AtanDown ^ 2) 5 q11EdgeS000G024082P04AtanP5 q11EdgeS000G024082P04AtanP6 q11EdgeS000G024082P04AtanP5_exact hBridge19
def q11EdgeS000G024082P04AtanSeries : QI := ⟨((37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Rat) / (3465 * 2 ^ 507)), ((37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G024082P04AtanShifted : QI := ⟨((37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Rat) / (3465 * 2 ^ 507)), ((37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G024082P04AtanPositive : QI := ⟨((42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Rat) / (66089630126953125 * 2 ^ 507)), ((42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS000G024082P04AtanValue : QI := ⟨((849270971525 : Rat) / 549755813888), ((424635485763 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ba1a42b51af5ab08 : q11EdgeS000G024082P04AtanSeries.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_644c37bb3d27424a : q11EdgeS000G024082P04AtanSeries.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanSeries_exact : atser q11EdgeS000G024082P04AtanRatio = q11EdgeS000G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082P04AtanRatio q11EdgeS000G024082P04AtanDown q11EdgeS000G024082P04AtanUp q11EdgeS000G024082P04AtanH0 q11EdgeS000G024082P04AtanP6 q11EdgeS000G024082P04AtanSeries
    q11EdgeS000G024082P04AtanDown_exact q11EdgeS000G024082P04AtanUp_exact q11EdgeS000G024082P04AtanH0_exact q11EdgeS000G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04AtanDown = N3.frac (14286656371) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G024082P04AtanUp = N3.frac (28573312743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082P04AtanH0 = N3.frac (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_303fb9fc6d87c026
  have hBridge7 : q11EdgeS000G024082P04AtanP6 = N3.frac (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b46bc7eaaf4e21b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14286656371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14286656371 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14286656371 : Int) * (8735822702219159299128920199831180473506590047651859350758165962033093445118404046528621448976653293006462398071512374957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (124805697064585788039164082523268727636273721414770629983505075421755438580539186020690310057869555198788905763580310385284764901047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) = N3.frac (124805697064585788039164082523268727636273721414770629983505075421755438580539186020690310057869555198788905763580310385284764901047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14286656371 : Int) * (72304809819731345209142803272691218360258382797321846978698837297074836552832901629469924291824715831424378340198778961841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1032993971865008184540600357824593645102337597797514966875714845160546633301313852163082775236685239648283656818715290861606488539011 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) = N3.frac (1032993971865008184540600357824593645102337597797514966875714845160546633301313852163082775236685239648283656818715290861606488539011) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1032993971865008184540600357824593645102337597797514966875714845160546633301313852163082775236685239648283656818715290861606488539011 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (79461074758846783426200027524968741930949045984424228221208834243118971792408757858698675018206556896021819755285791604738960656847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat)) = N3.frac (79461074758846783426200027524968741930949045984424228221208834243118971792408757858698675018206556896021819755285791604738960656847) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((124805697064585788039164082523268727636273721414770629983505075421755438580539186020690310057869555198788905763580310385284764901047 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (79461074758846783426200027524968741930949045984424228221208834243118971792408757858698675018206556896021819755285791604738960656847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) - ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat))) = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((124805697064585788039164082523268727636273721414770629983505075421755438580539186020690310057869555198788905763580310385284764901047 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (79461074758846783426200027524968741930949045984424228221208834243118971792408757858698675018206556896021819755285791604738960656847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (37720207404094873071885887130228820669786626034522799037864399693066251584335353587516028488674186801450601662776902986319153037325561394172061369660916423 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) + ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat))) = N3.frac (37720207404094873071885887130228820669786626034522799037864399693066251584335353587516028488674186801450601662776902986319153037325561394172061369660916423) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28573312743 : Int) * 549755813888 - (14286656371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G024082P04AtanUp - q11EdgeS000G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((37720207404094873071885887130228820669786626034522799037864399693066251584335353587516028488674186801450601662776902986319153037325561394172061369660916423 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) + ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P04AtanUp - q11EdgeS000G024082P04AtanDown)) = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082P04AtanSeries.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba1a42b51af5ab08
  have hBridge52 : q11EdgeS000G024082P04AtanSeries.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_644c37bb3d27424a
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) - ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat))) = q11EdgeS000G024082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanH0) + ((q11EdgeS000G024082P04AtanDown * q11EdgeS000G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G024082P04AtanUp - q11EdgeS000G024082P04AtanDown)) = q11EdgeS000G024082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae871cae9716db90 : q11EdgeS000G024082P04AtanShifted.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a30d4e50686f0ce : q11EdgeS000G024082P04AtanShifted.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanShifted_exact : atanS q11EdgeS000G024082P04AtanReduced = q11EdgeS000G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082P04AtanReduced q11EdgeS000G024082P04AtanRatio q11EdgeS000G024082P04AtanIndex q11EdgeS000G024082P04AtanSeries q11EdgeS000G024082P04AtanShifted
    q11EdgeS000G024082P04AtanIndex_exact q11EdgeS000G024082P04AtanRatio_exact q11EdgeS000G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04AtanSeries.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba1a42b51af5ab08
  have hBridge5 : q11EdgeS000G024082P04AtanSeries.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_644c37bb3d27424a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082P04AtanSeries.lo) = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082P04AtanSeries.hi) = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082P04AtanShifted.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae871cae9716db90
  have hBridge17 : q11EdgeS000G024082P04AtanShifted.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a30d4e50686f0ce
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082P04AtanSeries.lo) = q11EdgeS000G024082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082P04AtanSeries.hi) = q11EdgeS000G024082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_816d9f056856bcc0 : q11EdgeS000G024082P04AtanPositive.lo = N3.frac (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c75c39a6bbf74110 : q11EdgeS000G024082P04AtanPositive.hi = N3.frac (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082P04AtanPositive_exact : atanP q11EdgeS000G024082P04AtanMagnitude = q11EdgeS000G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082P04AtanMagnitude q11EdgeS000G024082P04AtanReduced q11EdgeS000G024082P04AtanShifted q11EdgeS000G024082P04AtanPositive
    q11EdgeS000G024082P04AtanReduced_exact q11EdgeS000G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04AtanMagnitude = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (8280410270305349369971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8065224958655349369970 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082P04AtanShifted.lo = N3.frac (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae871cae9716db90
  have hBridge24 : q11EdgeS000G024082P04AtanShifted.hi = N3.frac (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a30d4e50686f0ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (37720207405415290396940197809151822916030927944852253696596592690835658184079239460930394684196264517162881897160301462434347611096646261814729083111391943 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P04AtanShifted.hi) = N3.frac (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (37720207404094873071335221882150012460643059843774765656282922804394191682762376366211214014152794109489819844900731547029721826421430858351220372308966713 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P04AtanShifted.lo) = N3.frac (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082P04AtanPositive.lo = N3.frac (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_816d9f056856bcc0
  have hBridge46 : q11EdgeS000G024082P04AtanPositive.hi = N3.frac (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c75c39a6bbf74110
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082P04AtanShifted.hi) = q11EdgeS000G024082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082P04AtanShifted.lo) = q11EdgeS000G024082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082P04AtanValue_exact : atanI q11EdgeS000G024082P04AtanArgument = q11EdgeS000G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082P04AtanArgument q11EdgeS000G024082P04AtanMagnitude q11EdgeS000G024082P04AtanPositive q11EdgeS000G024082P04AtanValue
    q11EdgeS000G024082P04AtanMagnitude_exact q11EdgeS000G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04AtanArgument = N3.frac (8280410270305349369971) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (8280410270305349369971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280410270305349369971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082P04AtanPositive.lo = N3.frac (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_816d9f056856bcc0
  have hBridge10 : q11EdgeS000G024082P04AtanPositive.hi = N3.frac (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c75c39a6bbf74110
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1698541943050 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14224013412544896234045775233986313010646309599105495503378368509122240444352782101092484866108714056666762570679348315231308987497405671010794906438977364784712559624192 rfl
  have hInt13 : (42777713946062289451019840639772761897983950011253043975889654413604863094862993683957203325361551682662712790583343567237042466448564794566083101202420503535139666714517 : Int) * 1099511627776 < ((1698541943050 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13467144928178081255201544833170989387866055365589864593202697385538657027674066855622678390505685124309366239139976992500472735968153134970121470751422635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS000G024082P04AtanPositive.lo) = N3.frac (1698541943050) 1099511627776 := root129_rdn_cert (1698541943050 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1698541943052 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14224013576326936408491864207643426371671482607776066919680186934889585371389730584833782745287971757201665644342963744748980109906106269678871581885819016168480067026943 rfl
  have hInt17 : (42777713946087474412965642316314515565173149794058722761600357219843925727966841378976146482117961837016468776015043224187085803229045992246242648987580199687541807194219 : Int) * 1099511627776 ≤ (1698541943052 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13467144764396041080755455859513876026840882356919293176900878959771312100637118371881380511326427423774463165476361562982801613559452536302044795304580983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS000G024082P04AtanPositive.hi) = N3.frac (1698541943052) 1099511627776 := root129_rup_cert (1698541943052 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082P04AtanValue.lo = N3.frac (849270971525) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G024082P04AtanValue.hi = N3.frac (424635485763) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698541943050 : Int) * 549755813888 = (849270971525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082P04AtanPositive.lo) = q11EdgeS000G024082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698541943052 : Int) * 274877906944 = (424635485763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082P04AtanPositive.hi) = q11EdgeS000G024082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082P04 : EV := ⟨⟨((-828964754233 : Rat) / 1099511627776), ((-103620594123 : Rat) / 137438953472)⟩, ⟨((1109273151063 : Rat) / 2199023255552), ((554636576285 : Rat) / 1099511627776)⟩, ⟨((849270971525 : Rat) / 549755813888), ((424635485763 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G024082P04AtU_exact : edge q11EdgeS000G024082P04U q11EdgeS000G024082Y = q11EdgeS000G024082P04 := by
  refine q11Edge082_exact q11EdgeS000G024082P04U q11EdgeS000G024082Y q11EdgeS000G024082P04LogArgument q11EdgeS000G024082P04AtanArgument q11EdgeS000G024082P04LogValue q11EdgeS000G024082P04AtanValue q11EdgeS000G024082P04
    q11EdgeS000G024082P04LogArgument_exact q11EdgeS000G024082P04AtanArgument_exact q11EdgeS000G024082P04LogValue_exact q11EdgeS000G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082P04U = N3.frac (8280410270305349369971) (5001765973888747645000) := rfl
  have hBridge5 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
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
  have hInt17 : 0 < (5001765973888747645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001765973888747644999 rfl
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (8280410270305349369971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280410270305349369971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082P04LogValue.lo = N3.frac (1109273151063) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082P04LogValue.hi = N3.frac (554636576285) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109273151063 : Int) * (2199023255552 : Int) = (1109273151063 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) = N3.frac (1109273151063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554636576285 : Int) * (1099511627776 : Int) = (554636576285 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) = N3.frac (554636576285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082P04AtanValue.lo = N3.frac (849270971525) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G024082P04AtanValue.hi = N3.frac (424635485763) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109273151063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089750104489 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089750104489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8280410270305349369971 : Int) * (-1089750104489 : Int) * (10998999695410053671768073175040000 : Int) = (-9023577957277043209861547568899819 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9023577957277043209861547568899819) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (849270971525 : Int) * (4296484256019552215534403584 : Int) = (285547872942039688697265625 : Int) * 1000353194777749529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.lo) = N3.frac (285547872942039688697265625) (4296484256019552215534403584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296484256019552215534403584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9023577957277043209861547568899819 : Int) * 4296484256019552215534403584 + (285547872942039688697265625 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (-8292575402545421606796547568899819 : Int) * 10998999695410053671768073175040000 * 4296484256019552215534403584 := rfl
  have hBridge57 : ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.lo)) = N3.frac (-8292575402545421606796547568899819) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554636576285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544875051491 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544875051491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8280410270305349369971 : Int) * (-544875051491 : Int) * (5499499847705026835884036587520000 : Int) = (-4511788972399232466255693034176761 : Int) * 5001765973888747645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4511788972399232466255693034176761) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (424635485763 : Int) * (2148242128009776107767201792 : Int) = (142773936471187957873359375 : Int) * 1000353194777749529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.hi) = N3.frac (142773936471187957873359375) (2148242128009776107767201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148242128009776107767201792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499499847705026835884036587520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4511788972399232466255693034176761 : Int) * 2148242128009776107767201792 + (142773936471187957873359375 : Int) * 5499499847705026835884036587520000) * (5499499847705026835884036587520000 : Int) = (-4146287695032991294099893034176761 : Int) * 5499499847705026835884036587520000 * 2148242128009776107767201792 := rfl
  have hBridge77 : ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.hi)) = N3.frac (-4146287695032991294099893034176761) (5499499847705026835884036587520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-828964754233 : Int) * 10998999695410053671768073175040000 ≤ (-8292575402545421606796547568899819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6502035509486587784938087782547456 rfl
  have hInt80 : (-8292575402545421606796547568899819 : Int) * 1099511627776 < ((-828964754233 : Int)+1) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4496964185923465886829985392492543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.lo))) = N3.frac (-828964754233) 1099511627776 := root129_rdn_cert (-828964754233 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499499847705026835884036587520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-828964752984 : Int)-1) * 5499499847705026835884036587520000 < (-4146287695032991294099893034176761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519362353196389123045046525886463 rfl
  have hInt84 : (-4146287695032991294099893034176761 : Int) * 1099511627776 ≤ (-828964752984 : Int) * 5499499847705026835884036587520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4980137494508637712838990061633536 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.hi))) = N3.frac (-828964752984) 1099511627776 := root129_rup_cert (-828964752984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082P04.g.lo = N3.frac (-828964754233) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-828964754233 : Int) * 1099511627776 = (-828964754233 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.lo))) = q11EdgeS000G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082P04.g.hi = N3.frac (-103620594123) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-828964752984 : Int) * 137438953472 = (-103620594123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082P04AtanValue.hi))) = q11EdgeS000G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082P04.l.lo = N3.frac (1109273151063) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109273151063 : Int) * 2199023255552 = (1109273151063 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.lo) = q11EdgeS000G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082P04.l.hi = N3.frac (554636576285) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554636576285 : Int) * 1099511627776 = (554636576285 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082P04LogValue.hi) = q11EdgeS000G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082P04.a.lo = N3.frac (849270971525) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849270971525 : Int) * 549755813888 = (849270971525 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G024082P04AtanValue.lo = q11EdgeS000G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082P04.a.hi = N3.frac (424635485763) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424635485763 : Int) * 274877906944 = (424635485763 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G024082P04AtanValue.hi = q11EdgeS000G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082P04_exact : edge (q11EdgeS000G024082X - pinnedEdge 4) q11EdgeS000G024082Y = q11EdgeS000G024082P04 := by
  rw [q11EdgeS000G024082P04U_exact]
  exact q11EdgeS000G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
