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
def q11EdgeS000G024082F01U : Rat := ((19534383711555031571221 : Rat) / 5001765973888747645000)
def q11EdgeS000G024082F01LogArgument : Rat := ((381638451708616438514931037607314051995430841 : Rat) / 25017662857551252188479639546493046025000000)
def q11EdgeS000G024082F01AtanArgument : Rat := ((19534383711555031571221 : Rat) / 215185311650000000000)
theorem q11EdgeS000G024082F01U_exact : q11EdgeS000G024082X + frequencyEdge 1 = q11EdgeS000G024082F01U := by
  have hBridge1 : q11EdgeS000G024082X = N3.frac (12031734750721910103721) (5001765973888747645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031734750721910103721 : Int) * 2 + (3 : Int) * 5001765973888747645000) * (5001765973888747645000 : Int) = (19534383711555031571221 : Int) * 5001765973888747645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G024082X + frequencyEdge 1) = N3.frac (19534383711555031571221) (5001765973888747645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G024082F01U = N3.frac (19534383711555031571221) (5001765973888747645000) := rfl
  have hInt9 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19534383711555031571221 : Int) * 5001765973888747645000 = (19534383711555031571221 : Int) * 5001765973888747645000 := rfl
  have hBridge12 : (q11EdgeS000G024082X + frequencyEdge 1) = q11EdgeS000G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G024082F01LogArgument_exact : q11EdgeS000G024082F01U ^ 2 + q11EdgeS000G024082Y ^ 2 = q11EdgeS000G024082F01LogArgument := by
  have hBridge1 : q11EdgeS000G024082F01U = N3.frac (19534383711555031571221) (5001765973888747645000) := rfl
  have hInt2 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19534383711555031571221 : Int) * (19534383711555031571221 : Int) * (25017662857551252188479639546493046025000000 : Int) = (381592146990266530889208537607314051995430841 : Int) * 5001765973888747645000 * 5001765973888747645000 := rfl
  have hBridge6 : (q11EdgeS000G024082F01U * q11EdgeS000G024082F01U) = N3.frac (381592146990266530889208537607314051995430841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01U ^ 2) = (q11EdgeS000G024082F01U * q11EdgeS000G024082F01U) := pow_two q11EdgeS000G024082F01U
  have hBridge8 : (q11EdgeS000G024082F01U ^ 2) = N3.frac (381592146990266530889208537607314051995430841) (25017662857551252188479639546493046025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381592146990266530889208537607314051995430841 : Int) * 1000706514302050087539185581859721841 + (1852188733996305028900000000000000 : Int) * 25017662857551252188479639546493046025000000) * (25017662857551252188479639546493046025000000 : Int) = (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 * 1000706514302050087539185581859721841 := rfl
  have hBridge21 : ((q11EdgeS000G024082F01U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G024082F01LogArgument = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := rfl
  have hInt23 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 = (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 := rfl
  have hBridge26 : ((q11EdgeS000G024082F01U ^ 2) + (q11EdgeS000G024082Y ^ 2)) = q11EdgeS000G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G024082F01AtanArgument_exact : q11EdgeS000G024082F01U / q11EdgeS000G024082Y = q11EdgeS000G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G024082F01U = N3.frac (19534383711555031571221) (5001765973888747645000) := rfl
  have hBridge2 : q11EdgeS000G024082Y = N3.frac (43037062330000000) (1000353194777749529) := rfl
  have hInt3 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43037062330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19534383711555031571221 : Int) * 1000353194777749529 * (215185311650000000000 : Int) = (19534383711555031571221 : Int) * 5001765973888747645000 * (43037062330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G024082F01U / q11EdgeS000G024082Y) = N3.frac (19534383711555031571221) (215185311650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G024082F01AtanArgument = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hInt10 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19534383711555031571221 : Int) * 215185311650000000000 = (19534383711555031571221 : Int) * 215185311650000000000 := rfl
  have hBridge13 : (q11EdgeS000G024082F01U / q11EdgeS000G024082Y) = q11EdgeS000G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G024082F01LogK : Int := 4
def q11EdgeS000G024082F01LogDown : Rat := ((1048299149807 : Rat) / 1099511627776)
def q11EdgeS000G024082F01LogUp : Rat := ((65518696863 : Rat) / 68719476736)
def q11EdgeS000G024082F01LogY : Rat := ((-51212477969 : Rat) / 2147810777583)
theorem q11EdgeS000G024082F01LogK_exact : logRed q11EdgeS000G024082F01LogArgument = q11EdgeS000G024082F01LogK := by
  have hBridge1 : q11EdgeS000G024082F01LogArgument = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := rfl
  have hInt2 : (25017662857551252188479639546493046025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9312503528006935448570054615613705154069239 : Int) * 381638451708616438514931037607314051995430841 + (142060009689788592160910660098423982705539606 : Int) * 25017662857551252188479639546493046025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G024082F01LogArgument.num = (381638451708616438514931037607314051995430841 : Int) ∧ q11EdgeS000G024082F01LogArgument.den = (25017662857551252188479639546493046025000000 : Nat) := N3.canonical hInt2 (-9312503528006935448570054615613705154069239) (142060009689788592160910660098423982705539606) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381638451708616438514931037607314051995430841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381638451708616438514931037607314051995430841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381638451708616438514931037607314051995430841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25017662857551252188479639546493046025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25017662857551252188479639546493046025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25017662857551252188479639546493046025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400282605720820035015674232743888736400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381638451708616438514931037607314051995430841 : Int) * 1 * (400282605720820035015674232743888736400000000 : Int) = (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G024082F01LogArgument / pow2z (4 : Int)) = N3.frac (381638451708616438514931037607314051995430841) (400282605720820035015674232743888736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400282605720820035015674232743888736400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400282605720820035015674232743888736399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381638451708616438514931037607314051995430841 : Int) * 3 ≤ (4 : Int) * 400282605720820035015674232743888736400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456215067757430824517903818153612789613707477 rfl
  have hBridge42 : (q11EdgeS000G024082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400282605720820035015674232743888736400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400282605720820035015674232743888736399999999 rfl
  have hInt45 : (2 : Int) * 400282605720820035015674232743888736400000000 ≤ (381638451708616438514931037607314051995430841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344350143684209245513444647334164683186292523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G024082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G024082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381638451708616438514931037607314051995430841 : Int) - (Nat.log2 25017662857551252188479639546493046025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G024082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G024082F01LogDown_exact : rdn (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK) = q11EdgeS000G024082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogArgument = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400282605720820035015674232743888736400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381638451708616438514931037607314051995430841 : Int) * 1 * (400282605720820035015674232743888736400000000 : Int) = (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK) = N3.frac (381638451708616438514931037607314051995430841) (400282605720820035015674232743888736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400282605720820035015674232743888736400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048299149807 : Int) * 400282605720820035015674232743888736400000000 ≤ (381638451708616438514931037607314051995430841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386991650600377135706942449610931027542639616 rfl
  have hInt18 : (381638451708616438514931037607314051995430841 : Int) * 1099511627776 < ((1048299149807 : Int)+1) * 400282605720820035015674232743888736400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13290955120442899308731783132957708857360383 rfl
  have hBridge19 : (rdn (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK)) = N3.frac (1048299149807) 1099511627776 := root129_rdn_cert (1048299149807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F01LogDown = N3.frac (1048299149807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048299149807 : Int) * 1099511627776 = (1048299149807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK)) = q11EdgeS000G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F01LogUp_exact : rup (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK) = q11EdgeS000G024082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogArgument = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := rfl
  have hInt10 : (25017662857551252188479639546493046025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400282605720820035015674232743888736400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381638451708616438514931037607314051995430841 : Int) * 1 * (400282605720820035015674232743888736400000000 : Int) = (381638451708616438514931037607314051995430841 : Int) * 25017662857551252188479639546493046025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK) = N3.frac (381638451708616438514931037607314051995430841) (400282605720820035015674232743888736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400282605720820035015674232743888736400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048299149808 : Int)-1) * 400282605720820035015674232743888736400000000 < (381638451708616438514931037607314051995430841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386991650600377135706942449610931027542639615 rfl
  have hInt18 : (381638451708616438514931037607314051995430841 : Int) * 1099511627776 ≤ (1048299149808 : Int) * 400282605720820035015674232743888736400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13290955120442899308731783132957708857360384 rfl
  have hBridge19 : (rup (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK)) = N3.frac (1048299149808) 1099511627776 := root129_rup_cert (1048299149808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G024082F01LogUp = N3.frac (65518696863) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048299149808 : Int) * 68719476736 = (65518696863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G024082F01LogArgument / pow2z q11EdgeS000G024082F01LogK)) = q11EdgeS000G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G024082F01LogY_exact : logCoordinate q11EdgeS000G024082F01LogDown = q11EdgeS000G024082F01LogY := by
  have hBridge1 : q11EdgeS000G024082F01LogDown = N3.frac (1048299149807) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048299149807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51212477969 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G024082F01LogDown - (1 : Rat)) = N3.frac (-51212477969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048299149807 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147810777583 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G024082F01LogDown + (1 : Rat)) = N3.frac (2147810777583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51212477969 : Int) * 1099511627776 * (2147810777583 : Int) = (-51212477969 : Int) * 1099511627776 * (2147810777583 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G024082F01LogDown - (1 : Rat)) / (q11EdgeS000G024082F01LogDown + (1 : Rat))) = N3.frac (-51212477969) (2147810777583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G024082F01LogDown = ((q11EdgeS000G024082F01LogDown - (1 : Rat)) / (q11EdgeS000G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G024082F01LogDown = N3.frac (-51212477969) (2147810777583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt23 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51212477969 : Int) * 2147810777583 = (-51212477969 : Int) * 2147810777583 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G024082F01LogDown = q11EdgeS000G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G024082F01LogH0 : Rat := ((268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636 : Rat) / 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955)
def q11EdgeS000G024082F01LogH1 : Rat := ((19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521 : Rat) / 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595)
def q11EdgeS000G024082F01LogH2 : Rat := ((2520704768166248457421792717887285008425718288335652239554959542272840382496 : Rat) / 12598405382420239217146547907885532345894114217076687988992002616327093857355)
def q11EdgeS000G024082F01LogH3 : Rat := ((78063422856711357188294034800131080434292134833405 : Rat) / 546202319016847506638499026520273780614753411560239)
def q11EdgeS000G024082F01LogH4 : Rat := ((1880281739274671475623164 : Rat) / 16914667499772867349513593)
def q11EdgeS000G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F01LogP1 : Rat := ((2622717899725310364961 : Rat) / 4613091136301691095321889)
def q11EdgeS000G024082F01LogP2 : Rat := ((6878649181539543154552949399397859016531521 : Rat) / 21280609831825227531370091942348329114860522528321)
def q11EdgeS000G024082F01LogP3 : Rat := ((18040756334354615756030073722324073622611983901316881028870435681 : Rat) / 98169392590287578315427646035471680617356734159039127186950669737613718369)
def q11EdgeS000G024082F01LogP4 : Rat := ((47315814562694626917650710430229997476648830922216564970828431000047187100369186573441 : Rat) / 452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041)
def q11EdgeS000G024082F01LogP5 : Rat := ((124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801 : Rat) / 2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449)
def q11EdgeS000G024082F01LogP6 : Rat := ((325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761 : Rat) / 9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161)
theorem q11EdgeS000G024082F01LogH6_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 6 0 = q11EdgeS000G024082F01LogH6 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G024082F01LogH5_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 5 1 = q11EdgeS000G024082F01LogH5 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4613091136301691095321889 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH6)) = q11EdgeS000G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 5 0 q11EdgeS000G024082F01LogH6 q11EdgeS000G024082F01LogH5 q11EdgeS000G024082F01LogH6_exact hBridge32
theorem q11EdgeS000G024082F01LogH4_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 4 2 = q11EdgeS000G024082F01LogH4 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH4 = N3.frac (1880281739274671475623164) (16914667499772867349513593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50744002499318602048540779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (1 : Int) * (50744002499318602048540779 : Int) = (2622717899725310364961 : Int) * 4613091136301691095321889 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH5) = N3.frac (2622717899725310364961) (50744002499318602048540779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50744002499318602048540779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16914667499772867349513593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50744002499318602048540779 + (2622717899725310364961 : Int) * 9) * (16914667499772867349513593 : Int) = (1880281739274671475623164 : Int) * 9 * 50744002499318602048540779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH5)) = N3.frac (1880281739274671475623164) (16914667499772867349513593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16914667499772867349513593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16914667499772867349513593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880281739274671475623164 : Int) * 16914667499772867349513593 = (1880281739274671475623164 : Int) * 16914667499772867349513593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH5)) = q11EdgeS000G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 4 1 q11EdgeS000G024082F01LogH5 q11EdgeS000G024082F01LogH4 q11EdgeS000G024082F01LogH5_exact hBridge32
theorem q11EdgeS000G024082F01LogH3_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 3 3 = q11EdgeS000G024082F01LogH3 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH3 = N3.frac (78063422856711357188294034800131080434292134833405) (546202319016847506638499026520273780614753411560239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH4 = N3.frac (1880281739274671475623164) (16914667499772867349513593) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16914667499772867349513593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78028902716692500948357003788610540087821915937177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (1880281739274671475623164 : Int) * (78028902716692500948357003788610540087821915937177 : Int) = (4931448574122319991004430217220049495745556604 : Int) * 4613091136301691095321889 * 16914667499772867349513593 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH4) = N3.frac (4931448574122319991004430217220049495745556604) (78028902716692500948357003788610540087821915937177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78028902716692500948357003788610540087821915937177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (546202319016847506638499026520273780614753411560239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78028902716692500948357003788610540087821915937177 + (4931448574122319991004430217220049495745556604 : Int) * 7) * (546202319016847506638499026520273780614753411560239 : Int) = (78063422856711357188294034800131080434292134833405 : Int) * 7 * 78028902716692500948357003788610540087821915937177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH4)) = N3.frac (78063422856711357188294034800131080434292134833405) (546202319016847506638499026520273780614753411560239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (546202319016847506638499026520273780614753411560239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (546202319016847506638499026520273780614753411560239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78063422856711357188294034800131080434292134833405 : Int) * 546202319016847506638499026520273780614753411560239 = (78063422856711357188294034800131080434292134833405 : Int) * 546202319016847506638499026520273780614753411560239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH4)) = q11EdgeS000G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 3 2 q11EdgeS000G024082F01LogH4 q11EdgeS000G024082F01LogH3 q11EdgeS000G024082F01LogH4_exact hBridge32
theorem q11EdgeS000G024082F01LogH2_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 2 4 = q11EdgeS000G024082F01LogH2 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH2 = N3.frac (2520704768166248457421792717887285008425718288335652239554959542272840382496) (12598405382420239217146547907885532345894114217076687988992002616327093857355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH3 = N3.frac (78063422856711357188294034800131080434292134833405) (546202319016847506638499026520273780614753411560239) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546202319016847506638499026520273780614753411560239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2519681076484047843429309581577106469178822843415337597798400523265418771471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (78063422856711357188294034800131080434292134833405 : Int) * (2519681076484047843429309581577106469178822843415337597798400523265418771471 : Int) = (204738336440122798496627262035707849379088984062928351311803801484322205 : Int) * 4613091136301691095321889 * 546202319016847506638499026520273780614753411560239 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH3) = N3.frac (204738336440122798496627262035707849379088984062928351311803801484322205) (2519681076484047843429309581577106469178822843415337597798400523265418771471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2519681076484047843429309581577106469178822843415337597798400523265418771471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12598405382420239217146547907885532345894114217076687988992002616327093857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2519681076484047843429309581577106469178822843415337597798400523265418771471 + (204738336440122798496627262035707849379088984062928351311803801484322205 : Int) * 5) * (12598405382420239217146547907885532345894114217076687988992002616327093857355 : Int) = (2520704768166248457421792717887285008425718288335652239554959542272840382496 : Int) * 5 * 2519681076484047843429309581577106469178822843415337597798400523265418771471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH3)) = N3.frac (2520704768166248457421792717887285008425718288335652239554959542272840382496) (12598405382420239217146547907885532345894114217076687988992002616327093857355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12598405382420239217146547907885532345894114217076687988992002616327093857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12598405382420239217146547907885532345894114217076687988992002616327093857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2520704768166248457421792717887285008425718288335652239554959542272840382496 : Int) * 12598405382420239217146547907885532345894114217076687988992002616327093857355 = (2520704768166248457421792717887285008425718288335652239554959542272840382496 : Int) * 12598405382420239217146547907885532345894114217076687988992002616327093857355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH3)) = q11EdgeS000G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 2 3 q11EdgeS000G024082F01LogH3 q11EdgeS000G024082F01LogH2 q11EdgeS000G024082F01LogH3_exact hBridge32
theorem q11EdgeS000G024082F01LogH1_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 1 5 = q11EdgeS000G024082F01LogH1 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH1 = N3.frac (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521) (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH2 = N3.frac (2520704768166248457421792717887285008425718288335652239554959542272840382496) (12598405382420239217146547907885532345894114217076687988992002616327093857355) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12598405382420239217146547907885532345894114217076687988992002616327093857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (2520704768166248457421792717887285008425718288335652239554959542272840382496 : Int) * (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) = (6611097515392558532318869717245643601438215969072239740291532340879410318565768861170272596122656 : Int) * 4613091136301691095321889 * 12598405382420239217146547907885532345894114217076687988992002616327093857355 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH2) = N3.frac (6611097515392558532318869717245643601438215969072239740291532340879410318565768861170272596122656) (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 + (6611097515392558532318869717245643601438215969072239740291532340879410318565768861170272596122656 : Int) * 3) * (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) = (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521 : Int) * 3 * 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH2)) = N3.frac (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521) (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521 : Int) * 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 = (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521 : Int) * 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH2)) = q11EdgeS000G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 1 4 q11EdgeS000G024082F01LogH2 q11EdgeS000G024082F01LogH1 q11EdgeS000G024082F01LogH2_exact hBridge32
theorem q11EdgeS000G024082F01LogH0_exact : hsum (q11EdgeS000G024082F01LogY ^ 2) 0 6 = q11EdgeS000G024082F01LogH0 := by
  have hBridge1 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt2 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge6 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge8 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G024082F01LogH0 = N3.frac (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636) (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G024082F01LogH1 = N3.frac (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521) (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595) := rfl
  have hInt19 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2622717899725310364961 : Int) * (19379141831241500051448939935247527964485923161629115368989997223627635672203776255341208828721170521 : Int) * (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) = (50826022162112612010793309926795123489251219225337689252894271929974214856767477922046246266307757306800522908493624514681 : Int) * 4613091136301691095321889 * 58117592201178322478749863196590846962653454836980129387749117073860268785655631459440115668375143595 := rfl
  have hBridge23 : ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH1) = N3.frac (50826022162112612010793309926795123489251219225337689252894271929974214856767477922046246266307757306800522908493624514681) (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 + (50826022162112612010793309926795123489251219225337689252894271929974214856767477922046246266307757306800522908493624514681 : Int) * 1) * (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) = (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636 : Int) * 1 * 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH1)) = N3.frac (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636) (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636 : Int) * 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 = (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636 : Int) * 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G024082F01LogY ^ 2) * q11EdgeS000G024082F01LogH1)) = q11EdgeS000G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 0 5 q11EdgeS000G024082F01LogH1 q11EdgeS000G024082F01LogH0 q11EdgeS000G024082F01LogH1_exact hBridge32
theorem q11EdgeS000G024082F01LogP0_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F01LogP0 := by
  have hBridge1 : q11EdgeS000G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G024082F01LogP1_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F01LogP1 := by
  have hBridge1 : q11EdgeS000G024082F01LogP1 = N3.frac (2622717899725310364961) (4613091136301691095321889) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2622717899725310364961 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 1 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP0 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2622717899725310364961 : Int) * 4613091136301691095321889 = (2622717899725310364961 : Int) * 4613091136301691095321889 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP0 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 0 q11EdgeS000G024082F01LogP0 q11EdgeS000G024082F01LogP1 q11EdgeS000G024082F01LogP0_exact hBridge19
theorem q11EdgeS000G024082F01LogP2_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F01LogP2 := by
  have hBridge1 : q11EdgeS000G024082F01LogP2 = N3.frac (6878649181539543154552949399397859016531521) (21280609831825227531370091942348329114860522528321) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP1 = N3.frac (2622717899725310364961) (4613091136301691095321889) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21280609831825227531370091942348329114860522528321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2622717899725310364961 : Int) * (2622717899725310364961 : Int) * (21280609831825227531370091942348329114860522528321 : Int) = (6878649181539543154552949399397859016531521 : Int) * 4613091136301691095321889 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP1 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (6878649181539543154552949399397859016531521) (21280609831825227531370091942348329114860522528321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21280609831825227531370091942348329114860522528321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21280609831825227531370091942348329114860522528321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6878649181539543154552949399397859016531521 : Int) * 21280609831825227531370091942348329114860522528321 = (6878649181539543154552949399397859016531521 : Int) * 21280609831825227531370091942348329114860522528321 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP1 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 1 q11EdgeS000G024082F01LogP1 q11EdgeS000G024082F01LogP2 q11EdgeS000G024082F01LogP1_exact hBridge19
theorem q11EdgeS000G024082F01LogP3_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F01LogP3 := by
  have hBridge1 : q11EdgeS000G024082F01LogP3 = N3.frac (18040756334354615756030073722324073622611983901316881028870435681) (98169392590287578315427646035471680617356734159039127186950669737613718369) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP2 = N3.frac (6878649181539543154552949399397859016531521) (21280609831825227531370091942348329114860522528321) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (21280609831825227531370091942348329114860522528321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98169392590287578315427646035471680617356734159039127186950669737613718369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6878649181539543154552949399397859016531521 : Int) * (2622717899725310364961 : Int) * (98169392590287578315427646035471680617356734159039127186950669737613718369 : Int) = (18040756334354615756030073722324073622611983901316881028870435681 : Int) * 21280609831825227531370091942348329114860522528321 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP2 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (18040756334354615756030073722324073622611983901316881028870435681) (98169392590287578315427646035471680617356734159039127186950669737613718369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98169392590287578315427646035471680617356734159039127186950669737613718369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98169392590287578315427646035471680617356734159039127186950669737613718369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18040756334354615756030073722324073622611983901316881028870435681 : Int) * 98169392590287578315427646035471680617356734159039127186950669737613718369 = (18040756334354615756030073722324073622611983901316881028870435681 : Int) * 98169392590287578315427646035471680617356734159039127186950669737613718369 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP2 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 2 q11EdgeS000G024082F01LogP2 q11EdgeS000G024082F01LogP3 q11EdgeS000G024082F01LogP2_exact hBridge19
theorem q11EdgeS000G024082F01LogP4_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F01LogP4 := by
  have hBridge1 : q11EdgeS000G024082F01LogP4 = N3.frac (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441) (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP3 = N3.frac (18040756334354615756030073722324073622611983901316881028870435681) (98169392590287578315427646035471680617356734159039127186950669737613718369) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (98169392590287578315427646035471680617356734159039127186950669737613718369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18040756334354615756030073722324073622611983901316881028870435681 : Int) * (2622717899725310364961 : Int) * (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 : Int) = (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441 : Int) * 98169392590287578315427646035471680617356734159039127186950669737613718369 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP3 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441) (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441 : Int) * 452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 = (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441 : Int) * 452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP3 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 3 q11EdgeS000G024082F01LogP3 q11EdgeS000G024082F01LogP4 q11EdgeS000G024082F01LogP3_exact hBridge19
theorem q11EdgeS000G024082F01LogP5_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F01LogP5 := by
  have hBridge1 : q11EdgeS000G024082F01LogP5 = N3.frac (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801) (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP4 = N3.frac (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441) (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47315814562694626917650710430229997476648830922216564970828431000047187100369186573441 : Int) * (2622717899725310364961 : Int) * (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 : Int) = (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801 : Int) * 452864354814376538795453479453954651657039907820624384839603509666443652875238686696935966247079041 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP4 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801) (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801 : Int) * 2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 = (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801 : Int) * 2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP4 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 4 q11EdgeS000G024082F01LogP4 q11EdgeS000G024082F01LogP5 q11EdgeS000G024082F01LogP4_exact hBridge19
theorem q11EdgeS000G024082F01LogP6_exact : (q11EdgeS000G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F01LogP6 := by
  have hBridge1 : q11EdgeS000G024082F01LogP6 = N3.frac (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761) (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161) := rfl
  have hBridge2 : q11EdgeS000G024082F01LogP5 = N3.frac (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801) (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449) := rfl
  have hBridge3 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hInt4 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge8 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge10 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge9.trans hBridge8
  have hInt11 : (2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124096033793662706416944755740665176343602772194080334334715017783981565059899406618224414771880192739600801 : Int) * (2622717899725310364961 : Int) * (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 : Int) = (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761 : Int) * 2089104541141184479719856397207751514639411816752289370805363885331195876530972104000668963010313760352634913670145920428449 * 4613091136301691095321889 := rfl
  have hBridge15 : (q11EdgeS000G024082F01LogP5 * (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761) (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761 : Int) * 9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 = (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761 : Int) * 9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 := rfl
  have hBridge19 : (q11EdgeS000G024082F01LogP5 * (q11EdgeS000G024082F01LogY ^ 2)) = q11EdgeS000G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01LogY ^ 2) 5 q11EdgeS000G024082F01LogP5 q11EdgeS000G024082F01LogP6 q11EdgeS000G024082F01LogP5_exact hBridge19
def q11EdgeS000G024082F01LogPositive : QI := ⟨((2996050008773 : Rat) / 1099511627776), ((2996050008775 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082F01LogPositive_exact : logPos q11EdgeS000G024082F01LogArgument q11EdgeS000G024082F01LogK = q11EdgeS000G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G024082F01LogArgument q11EdgeS000G024082F01LogK q11EdgeS000G024082F01LogDown q11EdgeS000G024082F01LogUp q11EdgeS000G024082F01LogY q11EdgeS000G024082F01LogH0 q11EdgeS000G024082F01LogP6 q11EdgeS000G024082F01LogPositive
    q11EdgeS000G024082F01LogDown_exact q11EdgeS000G024082F01LogUp_exact q11EdgeS000G024082F01LogY_exact q11EdgeS000G024082F01LogH0_exact q11EdgeS000G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01LogDown = N3.frac (1048299149807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G024082F01LogUp = N3.frac (65518696863) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G024082F01LogY = N3.frac (-51212477969) (2147810777583) := rfl
  have hBridge7 : q11EdgeS000G024082F01LogH0 = N3.frac (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636) (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955) := rfl
  have hBridge8 : q11EdgeS000G024082F01LogP6 = N3.frac (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761) (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048299149807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048299149806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147810777583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147810777582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51212477969 : Int) * 1 < (0 : Int) * 2147810777583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51212477968 rfl
  have hBridge16 : q11EdgeS000G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G024082F01LogY) = N3.frac (51212477969) (2147810777583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51212477969) (2147810777583))
  have hInt18 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51212477969 : Int) * (268152575468614120842725697618254906168880434369102473609274592889433445036331520824674563165923240335894947777243886746165636 : Int) * (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) = (-13732757863517010514620393503185035154399951438522810844018379002421554356814900414813910777729542837247112172940508069527938728874873284 : Int) * 2147810777583 * 268101749446452008230714904308328111045391183149877135920021698617503470821474753346752516919656932578588147254335393121650955 := rfl
  have hBridge22 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0) = N3.frac (-13732757863517010514620393503185035154399951438522810844018379002421554356814900414813910777729542837247112172940508069527938728874873284) (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13732757863517010514620393503185035154399951438522810844018379002421554356814900414813910777729542837247112172940508069527938728874873284 : Int) * (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) = (-27465515727034021029240787006370070308799902877045621688036758004843108713629800829627821555459085674494224345881016139055877457749746568 : Int) * 1 * 575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) = N3.frac (-27465515727034021029240787006370070308799902877045621688036758004843108713629800829627821555459085674494224345881016139055877457749746568) (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20698945690154871424230075217662331546366183655198714038126582266557473257436720904064985277910037219526525113483828070928346805014472168989893558531156270850863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51212477969 : Int) * (325468889115556192449597254735434757583195223702115944941261084226216814849458455290387836661221872453713929053563978410757933761 : Int) * (20698945690154871424230075217662331546366183655198714038126582266557473257436720904064985277910037219526525113483828070928346805014472168989893558531156270850863 : Int) = (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 2147810777583 * 9637229641546009685195257576079057163382551240893921012616944474993569058022968539764243216304284064229335740984656272601565495398275248142448020161 := rfl
  have hBridge32 : ((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) = N3.frac (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409) (20698945690154871424230075217662331546366183655198714038126582266557473257436720904064985277910037219526525113483828070928346805014472168989893558531156270850863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147810777583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51212477969 : Int) * (-51212477969 : Int) * (4613091136301691095321889 : Int) = (2622717899725310364961 : Int) * 2147810777583 * 2147810777583 := rfl
  have hBridge37 : (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) = N3.frac (2622717899725310364961) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G024082F01LogY ^ 2) = (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogY) := pow_two q11EdgeS000G024082F01LogY
  have hBridge39 : (q11EdgeS000G024082F01LogY ^ 2) = N3.frac (2622717899725310364961) (4613091136301691095321889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4613091136301691095321889 - (2622717899725310364961 : Int) * 1) * (4613091136301691095321889 : Int) = (4610468418401965784956928 : Int) * 1 * 4613091136301691095321889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2)) = N3.frac (4610468418401965784956928) (4613091136301691095321889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20698945690154871424230075217662331546366183655198714038126582266557473257436720904064985277910037219526525113483828070928346805014472168989893558531156270850863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4613091136301691095321889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20687177551663132572394884938128770859011259369440547331409818488829706966530391254125079987870921816186249345288614238595387397726486341199001812247520032587776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4610468418401965784956928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 4613091136301691095321889 * (20687177551663132572394884938128770859011259369440547331409818488829706966530391254125079987870921816186249345288614238595387397726486341199001812247520032587776 : Int) = (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 20698945690154871424230075217662331546366183655198714038126582266557473257436720904064985277910037219526525113483828070928346805014472168989893558531156270850863 * (4610468418401965784956928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))) = N3.frac (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409) (20687177551663132572394884938128770859011259369440547331409818488829706966530391254125079987870921816186249345288614238595387397726486341199001812247520032587776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20687177551663132572394884938128770859011259369440547331409818488829706966530391254125079987870921816186249345288614238595387397726486341199001812247520032587776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * (10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 : Int) = (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 1 * 20687177551663132572394884938128770859011259369440547331409818488829706966530391254125079987870921816186249345288614238595387397726486341199001812247520032587776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2)))) = N3.frac (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409) (10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G024082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G024082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((65518696863 : Int) * 1099511627776 - (1048299149807 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048299149807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048299149807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048299149807 : Int) = (1 : Int) * 1099511627776 * (1048299149807 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) / q11EdgeS000G024082F01LogDown) = N3.frac (1) (1048299149807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27465515727034021029240787006370070308799902877045621688036758004843108713629800829627821555459085674494224345881016139055877457749746568 : Int) * 10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 - (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765) * (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) = (-27134762754559898648486726107595059796003218616093319690426734742964982732277653898788358016693656753078005082447324244963645311186655594582823252249490015875303 : Int) * 575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 * 10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) = N3.frac (-27134762754559898648486726107595059796003218616093319690426734742964982732277653898788358016693656753078005082447324244963645311186655594582823252249490015875303) (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27134762754559898648486726107595059796003218616093319690426734742964982732277653898788358016693656753078005082447324244963645311186655594582823252249490015875303 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840) * (54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000 : Int) = (147837038474087934207271874548555222501147015434606909569743616314299156640790190119454914759489020443146500227442821646717156641971032815109940579166203543326129816827230177737 : Int) * 568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogK : Rat) * L2.lo)) = N3.frac (147837038474087934207271874548555222501147015434606909569743616314299156640790190119454914759489020443146500227442821646717156641971032815109940579166203543326129816827230177737) (54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27465515727034021029240787006370070308799902877045621688036758004843108713629800829627821555459085674494224345881016139055877457749746568 : Int) * 10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 + (16668068313425325401006523551061333446366241078470639448987950275012182042695243193139758582478395659656752563884074265292932315327173811409 : Int) * 575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765) * (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) = (-27134762754559898646653238593118274001892501025476573011326448224333212392888979368537017991997180001832631638374700722401402529159407425400600697563500896620313 : Int) * 575831826949946727618503694686457636967099208089549978531294784605892605759273041760491654993070720299214013810641407168491127371264541765 * 10343588775831566286197442469064385429505629684720273665704909244414853483265195627062539993935460908093124672644307119297693698863243170599500906123760016293888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) = N3.frac (-27134762754559898646653238593118274001892501025476573011326448224333212392888979368537017991997180001832631638374700722401402529159407425400600697563500896620313) (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048299149807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27134762754559898646653238593118274001892501025476573011326448224333212392888979368537017991997180001832631638374700722401402529159407425400600697563500896620313 : Int) * 1048299149807 + (1 : Int) * 568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840) * (81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120 : Int) = (-3876394679145316077353528304515634388848049882207066137694379749100224246039781834003269443605411877285376513358401294290200906831778014907784700769861856325599 : Int) * 568897382670736145740859335798541198622809632659615051613770008442816941579585759488439699666450349945121856995436891561373153437478374382972549836806800896163840 * 1048299149807 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) / q11EdgeS000G024082F01LogDown)) = N3.frac (-3876394679145316077353528304515634388848049882207066137694379749100224246039781834003269443605411877285376513358401294290200906831778014907784700769861856325599) (81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3876394679145316077353528304515634388848049882207066137694379749100224246039781834003269443605411877285376513358401294290200906831778014907784700769861856325599 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120) * (7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000 : Int) = (21119576924877098398243096879862744107255358496358350612246542484197989844651718208333591824480243514632660654783455414022631220428741102325453533281710229404931738546119748689 : Int) * 81271054667248020820122762256934456946115661808516435944824286920402420225655108498348528523778621420731693856490984508767593348211196340424649976686685842309120 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) / q11EdgeS000G024082F01LogDown)) + ((q11EdgeS000G024082F01LogK : Rat) * L2.hi)) = N3.frac (21119576924877098398243096879862744107255358496358350612246542484197989844651718208333591824480243514632660654783455414022631220428741102325453533281710229404931738546119748689) (7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996050008773 : Int) * 54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000 ≤ (147837038474087934207271874548555222501147015434606909569743616314299156640790190119454914759489020443146500227442821646717156641971032815109940579166203543326129816827230177737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5921470231888401805564234993064078361107260545238186182495924981144131161863414176147363899004863464430386163616967252830167215417786875577400992027533701996568485038666022912 rfl
  have hInt115 : (147837038474087934207271874548555222501147015434606909569743616314299156640790190119454914759489020443146500227442821646717156641971032815109940579166203543326129816827230177737 : Int) * 1099511627776 < ((2996050008773 : Int)+1) * 54254282252381910871587689952711219656258548036538605843903542370111173780401779126018495527882609362137017917197884708535495132205808103844885810547523584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48332812020493509066023454959647141295151287491300419661407617388967042618538364949871131628877745897706631753580917455705327916788021228267484818519989882003431514961333977087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogK : Rat) * L2.lo))) = N3.frac (2996050008773) 1099511627776 := root129_rdn_cert (2996050008773 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996050008775 : Int)-1) * 7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000 < (21119576924877098398243096879862744107255358496358350612246542484197989844651718208333591824480243514632660654783455414022631220428741102325453533281710229404931738546119748689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224564421820538914460875080539136474546062565017013831147291941815326503993895640899440344820123490370250708513180199641785532588788178032928989713743403009768529662431985663 rfl
  have hInt119 : (21119576924877098398243096879862744107255358496358350612246542484197989844651718208333591824480243514632660654783455414022631220428741102325453533281710229404931738546119748689 : Int) * 1099511627776 ≤ (2996050008775 : Int) * 7750611750340272981655384278958745665179792576648372263414791767158739111485968446574070789697515623162431131028269244076499304600829729120697972935360512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6526047328519734067194509198419609190633730011631358432267499825343412607492072805674630444877392132792180422515089044434713772012041551087768983221617108990231470337568014336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) / q11EdgeS000G024082F01LogDown)) + ((q11EdgeS000G024082F01LogK : Rat) * L2.hi))) = N3.frac (2996050008775) 1099511627776 := root129_rup_cert (2996050008775 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G024082F01LogPositive.lo = N3.frac (2996050008773) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G024082F01LogPositive.hi = N3.frac (2996050008775) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996050008773 : Int) * 1099511627776 = (2996050008773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogK : Rat) * L2.lo))) = q11EdgeS000G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996050008775 : Int) * 1099511627776 = (2996050008775 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G024082F01LogY * q11EdgeS000G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G024082F01LogY) * q11EdgeS000G024082F01LogP6) / ((1 : Rat) - (q11EdgeS000G024082F01LogY ^ 2))))) + ((q11EdgeS000G024082F01LogUp - q11EdgeS000G024082F01LogDown) / q11EdgeS000G024082F01LogDown)) + ((q11EdgeS000G024082F01LogK : Rat) * L2.hi))) = q11EdgeS000G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G024082F01LogValue : QI := ⟨((2996050008773 : Rat) / 1099511627776), ((2996050008775 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G024082F01LogValue_exact : logI q11EdgeS000G024082F01LogArgument = q11EdgeS000G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G024082F01LogArgument q11EdgeS000G024082F01LogK q11EdgeS000G024082F01LogPositive q11EdgeS000G024082F01LogValue q11EdgeS000G024082F01LogK_exact q11EdgeS000G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01LogArgument = N3.frac (381638451708616438514931037607314051995430841) (25017662857551252188479639546493046025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25017662857551252188479639546493046025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25017662857551252188479639546493046024999999 rfl
  have hInt7 : (0 : Int) * 25017662857551252188479639546493046025000000 < (381638451708616438514931037607314051995430841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381638451708616438514931037607314051995430840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F01LogPositive.lo = N3.frac (2996050008773) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G024082F01LogPositive.hi = N3.frac (2996050008775) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G024082F01LogValue.lo = N3.frac (2996050008773) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G024082F01LogValue.hi = N3.frac (2996050008775) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996050008773 : Int) * 1099511627776 = (2996050008773 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G024082F01LogPositive.lo = q11EdgeS000G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996050008775 : Int) * 1099511627776 = (2996050008775 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G024082F01LogPositive.hi = q11EdgeS000G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G024082F01AtanMagnitude : Rat := ((19534383711555031571221 : Rat) / 215185311650000000000)
def q11EdgeS000G024082F01AtanReduced : Rat := ((215185311650000000000 : Rat) / 19534383711555031571221)
def q11EdgeS000G024082F01AtanRatio : Rat := ((215185311650000000000 : Rat) / 19534383711555031571221)
def q11EdgeS000G024082F01AtanDown : Rat := ((1513989101 : Rat) / 137438953472)
def q11EdgeS000G024082F01AtanUp : Rat := ((12111912809 : Rat) / 1099511627776)
def q11EdgeS000G024082F01AtanIndex : Nat := 0
theorem q11EdgeS000G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G024082F01AtanArgument = q11EdgeS000G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G024082F01AtanArgument = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (0 : Int) * 215185311650000000000 ≤ (19534383711555031571221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534383711555031571221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G024082F01AtanMagnitude = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534383711555031571221 : Int) * 215185311650000000000 = (19534383711555031571221 : Int) * 215185311650000000000 := rfl
  have hBridge11 : q11EdgeS000G024082F01AtanArgument = q11EdgeS000G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G024082F01AtanMagnitude = q11EdgeS000G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G024082F01AtanMagnitude = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt5 : (1 : Int) * 215185311650000000000 < (19534383711555031571221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19319198399905031571220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (215185311650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 215185311650000000000 * (19534383711555031571221 : Int) = (215185311650000000000 : Int) * 1 * (19534383711555031571221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G024082F01AtanMagnitude) = N3.frac (215185311650000000000) (19534383711555031571221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G024082F01AtanReduced = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hInt14 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (215185311650000000000 : Int) * 19534383711555031571221 = (215185311650000000000 : Int) * 19534383711555031571221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G024082F01AtanMagnitude) = q11EdgeS000G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G024082F01AtanIndex_exact : atIdx q11EdgeS000G024082F01AtanReduced = q11EdgeS000G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G024082F01AtanReduced = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19534383711555031571221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19534383711555031571220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (215185311650000000000 : Int) * 8 < (1 : Int) * 19534383711555031571221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17812901218355031571220 rfl
  have hBridge13 : q11EdgeS000G024082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G024082F01AtanIndex]
theorem q11EdgeS000G024082F01AtanRatio_exact : (q11EdgeS000G024082F01AtanReduced - (q11EdgeS000G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G024082F01AtanReduced * ((q11EdgeS000G024082F01AtanIndex : Rat) / 4)) = q11EdgeS000G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G024082F01AtanReduced = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G024082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G024082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G024082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((215185311650000000000 : Int) * 1 - (0 : Int) * 19534383711555031571221) * (19534383711555031571221 : Int) = (215185311650000000000 : Int) * 19534383711555031571221 * 1 := rfl
  have hBridge16 : (q11EdgeS000G024082F01AtanReduced - ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (215185311650000000000) (19534383711555031571221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215185311650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19534383711555031571221 * 1 := rfl
  have hBridge22 : (q11EdgeS000G024082F01AtanReduced * ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G024082F01AtanReduced * ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (215185311650000000000 : Int) * 1 * (19534383711555031571221 : Int) = (215185311650000000000 : Int) * 19534383711555031571221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F01AtanReduced - ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F01AtanReduced * ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (215185311650000000000) (19534383711555031571221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G024082F01AtanRatio = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hInt35 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19534383711555031571221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (215185311650000000000 : Int) * 19534383711555031571221 = (215185311650000000000 : Int) * 19534383711555031571221 := rfl
  have hBridge38 : ((q11EdgeS000G024082F01AtanReduced - ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G024082F01AtanReduced * ((q11EdgeS000G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G024082F01AtanDown_exact : rdn q11EdgeS000G024082F01AtanRatio = q11EdgeS000G024082F01AtanDown := by
  have hBridge1 : q11EdgeS000G024082F01AtanRatio = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hInt2 : 0 < (19534383711555031571221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12111912808 : Int) * 19534383711555031571221 ≤ (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13407391906084005901432 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 < ((12111912808 : Int)+1) * 19534383711555031571221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126991805471025669788 rfl
  have hBridge5 : (rdn q11EdgeS000G024082F01AtanRatio) = N3.frac (12111912808) 1099511627776 := root129_rdn_cert (12111912808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12111912808 : Int) * 137438953472 = (1513989101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G024082F01AtanRatio) = q11EdgeS000G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G024082F01AtanUp_exact : rup q11EdgeS000G024082F01AtanRatio = q11EdgeS000G024082F01AtanUp := by
  have hBridge1 : q11EdgeS000G024082F01AtanRatio = N3.frac (215185311650000000000) (19534383711555031571221) := rfl
  have hInt2 : 0 < (19534383711555031571221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12111912809 : Int)-1) * 19534383711555031571221 < (215185311650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13407391906084005901431 rfl
  have hInt4 : (215185311650000000000 : Int) * 1099511627776 ≤ (12111912809 : Int) * 19534383711555031571221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6126991805471025669789 rfl
  have hBridge5 : (rup q11EdgeS000G024082F01AtanRatio) = N3.frac (12111912809) 1099511627776 := root129_rup_cert (12111912809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G024082F01AtanUp = N3.frac (12111912809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12111912809 : Int) * 1099511627776 = (12111912809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G024082F01AtanRatio) = q11EdgeS000G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G024082F01AtanH0 : Rat := ((8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G024082F01AtanH1 : Rat := ((147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G024082F01AtanH2 : Rat := ((4670405952101231058898721806085293212982870015751493015943855243096477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G024082F01AtanH3 : Rat := ((35321046799891061634918226947651881180408936239 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G024082F01AtanH4 : Rat := ((207763495779282868308815 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G024082F01AtanP1 : Rat := ((2292162997946788201 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G024082F01AtanP2 : Rat := ((5254011209156407770553204691552816401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G024082F01AtanP3 : Rat := ((12043050084425981297856352054448653670206964733786084601 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G024082F01AtanP4 : Rat := ((27604633785941178040346938551269193897370740749755718273895480155214592801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G024082F01AtanP5 : Rat := ((63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G024082F01AtanP6 : Rat := ((145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G024082F01AtanH6_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 6 0 = q11EdgeS000G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G024082F01AtanH5_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 5 1 = q11EdgeS000G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2292162997946788201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH6)) = q11EdgeS000G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 5 0 q11EdgeS000G024082F01AtanH6 q11EdgeS000G024082F01AtanH5 q11EdgeS000G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b516bd36926ad66 : q11EdgeS000G024082F01AtanH4 = N3.frac (207763495779282868308815) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanH4_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 4 2 = q11EdgeS000G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH4 = N3.frac (207763495779282868308815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b516bd36926ad66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2292162997946788201 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2292162997946788201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH5) = N3.frac (-2292162997946788201) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2292162997946788201 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207763495779282868308815 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH5)) = N3.frac (207763495779282868308815) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207763495779282868308815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207763495779282868308815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH5)) = q11EdgeS000G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 4 1 q11EdgeS000G024082F01AtanH5 q11EdgeS000G024082F01AtanH4 q11EdgeS000G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_937faca4dac1f5e7 : q11EdgeS000G024082F01AtanH3 = N3.frac (35321046799891061634918226947651881180408936239) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanH3_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 3 3 = q11EdgeS000G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH3 = N3.frac (35321046799891061634918226947651881180408936239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_937faca4dac1f5e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH4 = N3.frac (207763495779282868308815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b516bd36926ad66
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2292162997946788201 : Int) * (207763495779282868308815 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-476227797349345896335828031874777866291815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH4) = N3.frac (-476227797349345896335828031874777866291815) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-476227797349345896335828031874777866291815 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35321046799891061634918226947651881180408936239 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH4)) = N3.frac (35321046799891061634918226947651881180408936239) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35321046799891061634918226947651881180408936239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35321046799891061634918226947651881180408936239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH4)) = q11EdgeS000G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 3 2 q11EdgeS000G024082F01AtanH4 q11EdgeS000G024082F01AtanH3 q11EdgeS000G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67564a6d214eaedd : q11EdgeS000G024082F01AtanH2 = N3.frac (4670405952101231058898721806085293212982870015751493015943855243096477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanH2_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 2 4 = q11EdgeS000G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH2 = N3.frac (4670405952101231058898721806085293212982870015751493015943855243096477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_67564a6d214eaedd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH3 = N3.frac (35321046799891061634918226947651881180408936239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_937faca4dac1f5e7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2292162997946788201 : Int) * (35321046799891061634918226947651881180408936239 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-80961596523457105467711548171560244953051090732233281469046516039 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH3) = N3.frac (-80961596523457105467711548171560244953051090732233281469046516039) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-80961596523457105467711548171560244953051090732233281469046516039 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670405952101231058898721806085293212982870015751493015943855243096477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH3)) = N3.frac (4670405952101231058898721806085293212982870015751493015943855243096477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670405952101231058898721806085293212982870015751493015943855243096477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670405952101231058898721806085293212982870015751493015943855243096477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH3)) = q11EdgeS000G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 2 3 q11EdgeS000G024082F01AtanH3 q11EdgeS000G024082F01AtanH2 q11EdgeS000G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23f704a27548edd0 : q11EdgeS000G024082F01AtanH1 = N3.frac (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanH1_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 1 5 = q11EdgeS000G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH1 = N3.frac (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_23f704a27548edd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH2 = N3.frac (4670405952101231058898721806085293212982870015751493015943855243096477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_67564a6d214eaedd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2292162997946788201 : Int) * (4670405952101231058898721806085293212982870015751493015943855243096477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-10705331708796881480684394418645764388677540258643940784680633753379731303077300128267877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH2) = N3.frac (-10705331708796881480684394418645764388677540258643940784680633753379731303077300128267877) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-10705331708796881480684394418645764388677540258643940784680633753379731303077300128267877 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH2)) = N3.frac (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH2)) = q11EdgeS000G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 1 4 q11EdgeS000G024082F01AtanH2 q11EdgeS000G024082F01AtanH1 q11EdgeS000G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ddea585112dd13fd : q11EdgeS000G024082F01AtanH0 = N3.frac (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanH0_exact : hsum (-q11EdgeS000G024082F01AtanDown ^ 2) 0 6 = q11EdgeS000G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge8 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (-2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G024082F01AtanH0 = N3.frac (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ddea585112dd13fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G024082F01AtanH1 = N3.frac (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_23f704a27548edd0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2292162997946788201 : Int) * (147037829209936917471022738737633340236514197127501129152011708054016020345362791177485730203 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-337034671413436828727942566895876722283145952120971970527265387007484219680238789205636286018112284593069734803 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH1) = N3.frac (-337034671413436828727942566895876722283145952120971970527265387007484219680238789205636286018112284593069734803) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-337034671413436828727942566895876722283145952120971970527265387007484219680238789205636286018112284593069734803 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH1)) = N3.frac (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G024082F01AtanDown ^ 2)) * q11EdgeS000G024082F01AtanH1)) = q11EdgeS000G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G024082F01AtanDown ^ 2) 0 5 q11EdgeS000G024082F01AtanH1 q11EdgeS000G024082F01AtanH0 q11EdgeS000G024082F01AtanH1_exact hBridge33
theorem q11EdgeS000G024082F01AtanP0_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d442f12cf0165adf : q11EdgeS000G024082F01AtanP1 = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP1_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP1 = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d442f12cf0165adf
  have hBridge2 : q11EdgeS000G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP0 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2292162997946788201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2292162997946788201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP0 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 0 q11EdgeS000G024082F01AtanP0 q11EdgeS000G024082F01AtanP1 q11EdgeS000G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85a93e1fad9a1359 : q11EdgeS000G024082F01AtanP2 = N3.frac (5254011209156407770553204691552816401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP2_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP2 = N3.frac (5254011209156407770553204691552816401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_85a93e1fad9a1359
  have hBridge2 : q11EdgeS000G024082F01AtanP1 = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d442f12cf0165adf
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2292162997946788201 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5254011209156407770553204691552816401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP1 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (5254011209156407770553204691552816401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5254011209156407770553204691552816401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5254011209156407770553204691552816401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP1 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 1 q11EdgeS000G024082F01AtanP1 q11EdgeS000G024082F01AtanP2 q11EdgeS000G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9733b07b181540bf : q11EdgeS000G024082F01AtanP3 = N3.frac (12043050084425981297856352054448653670206964733786084601) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP3_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP3 = N3.frac (12043050084425981297856352054448653670206964733786084601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9733b07b181540bf
  have hBridge2 : q11EdgeS000G024082F01AtanP2 = N3.frac (5254011209156407770553204691552816401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_85a93e1fad9a1359
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5254011209156407770553204691552816401 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12043050084425981297856352054448653670206964733786084601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP2 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (12043050084425981297856352054448653670206964733786084601) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12043050084425981297856352054448653670206964733786084601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12043050084425981297856352054448653670206964733786084601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP2 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 2 q11EdgeS000G024082F01AtanP2 q11EdgeS000G024082F01AtanP3 q11EdgeS000G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9a4b344ee05eaf6 : q11EdgeS000G024082F01AtanP4 = N3.frac (27604633785941178040346938551269193897370740749755718273895480155214592801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP4_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP4 = N3.frac (27604633785941178040346938551269193897370740749755718273895480155214592801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c9a4b344ee05eaf6
  have hBridge2 : q11EdgeS000G024082F01AtanP3 = N3.frac (12043050084425981297856352054448653670206964733786084601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9733b07b181540bf
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12043050084425981297856352054448653670206964733786084601 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (27604633785941178040346938551269193897370740749755718273895480155214592801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP3 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (27604633785941178040346938551269193897370740749755718273895480155214592801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27604633785941178040346938551269193897370740749755718273895480155214592801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (27604633785941178040346938551269193897370740749755718273895480155214592801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP3 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 3 q11EdgeS000G024082F01AtanP3 q11EdgeS000G024082F01AtanP4 q11EdgeS000G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffe53cecc7d5ee89 : q11EdgeS000G024082F01AtanP5 = N3.frac (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP5_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP5 = N3.frac (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ffe53cecc7d5ee89
  have hBridge2 : q11EdgeS000G024082F01AtanP4 = N3.frac (27604633785941178040346938551269193897370740749755718273895480155214592801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c9a4b344ee05eaf6
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27604633785941178040346938551269193897370740749755718273895480155214592801 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP4 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP4 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 4 q11EdgeS000G024082F01AtanP4 q11EdgeS000G024082F01AtanP5 q11EdgeS000G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e83f15ca13a3bd66 : q11EdgeS000G024082F01AtanP6 = N3.frac (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanP6_exact : (q11EdgeS000G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G024082F01AtanP6 = N3.frac (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e83f15ca13a3bd66
  have hBridge2 : q11EdgeS000G024082F01AtanP5 = N3.frac (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ffe53cecc7d5ee89
  have hBridge3 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1513989101 : Int) * (1513989101 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2292162997946788201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G024082F01AtanDown ^ 2) = (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanDown) := pow_two q11EdgeS000G024082F01AtanDown
  have hBridge10 : (q11EdgeS000G024082F01AtanDown ^ 2) = N3.frac (2292162997946788201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63274320136006128684127292638092817004385133893881916481078538351335033131061609684006341001 : Int) * (2292162997946788201 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G024082F01AtanP5 * (q11EdgeS000G024082F01AtanDown ^ 2)) = N3.frac (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G024082F01AtanP5 * (q11EdgeS000G024082F01AtanDown ^ 2)) = q11EdgeS000G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G024082F01AtanDown ^ 2) 5 q11EdgeS000G024082F01AtanP5 q11EdgeS000G024082F01AtanP6 q11EdgeS000G024082F01AtanP5_exact hBridge19
def q11EdgeS000G024082F01AtanSeries : QI := ⟨((3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Rat) / (45045 * 2 ^ 481)), ((3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G024082F01AtanShifted : QI := ⟨((3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Rat) / (45045 * 2 ^ 481)), ((3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G024082F01AtanPositive : QI := ⟨((8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G024082F01AtanValue : QI := ⟨((1714997403245 : Rat) / 1099511627776), ((1714997403247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32bf9e6828b27416 : q11EdgeS000G024082F01AtanSeries.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62191aaf8e98cabb : q11EdgeS000G024082F01AtanSeries.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanSeries_exact : atser q11EdgeS000G024082F01AtanRatio = q11EdgeS000G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G024082F01AtanRatio q11EdgeS000G024082F01AtanDown q11EdgeS000G024082F01AtanUp q11EdgeS000G024082F01AtanH0 q11EdgeS000G024082F01AtanP6 q11EdgeS000G024082F01AtanSeries
    q11EdgeS000G024082F01AtanDown_exact q11EdgeS000G024082F01AtanUp_exact q11EdgeS000G024082F01AtanH0_exact q11EdgeS000G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01AtanDown = N3.frac (1513989101) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G024082F01AtanUp = N3.frac (12111912809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G024082F01AtanH0 = N3.frac (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ddea585112dd13fd
  have hBridge7 : q11EdgeS000G024082F01AtanP6 = N3.frac (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e83f15ca13a3bd66
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1513989101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513989101 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G024082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1513989101 : Int) * (8332667815823390669039611531737158190331018646782423260478254268164715290330968855970952601822882809065197334709357 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (12615568255410088813791069996323973096874045813456357534732961009508110222329137530710461011747437305324972763164215500718057 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) = N3.frac (12615568255410088813791069996323973096874045813456357534732961009508110222329137530710461011747437305324972763164215500718057) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1513989101 : Int) * (145035055335992635266044199324646244440764432931050663675905260871328148358158475011369416208740682065929329201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) = N3.frac (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat)) = N3.frac (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12615568255410088813791069996323973096874045813456357534732961009508110222329137530710461011747437305324972763164215500718057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) - ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat))) = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12615568255410088813791069996323973096874045813456357534732961009508110222329137530710461011747437305324972763164215500718057 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (219581493041624742809059153161785974763899191566056189284137161267752580008762975597994147224766133583123167846555038301 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3097917507968550130773659543449146524428798032450796322977665129724682425690550448890433116346760628448705501806884455562335266473613053016174963909 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) + ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat))) = N3.frac (3097917507968550130773659543449146524428798032450796322977665129724682425690550448890433116346760628448705501806884455562335266473613053016174963909) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12111912809 : Int) * 137438953472 - (1513989101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G024082F01AtanUp - q11EdgeS000G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3097917507968550130773659543449146524428798032450796322977665129724682425690550448890433116346760628448705501806884455562335266473613053016174963909 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) + ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F01AtanUp - q11EdgeS000G024082F01AtanDown)) = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G024082F01AtanSeries.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32bf9e6828b27416
  have hBridge52 : q11EdgeS000G024082F01AtanSeries.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62191aaf8e98cabb
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) - ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat))) = q11EdgeS000G024082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanH0) + ((q11EdgeS000G024082F01AtanDown * q11EdgeS000G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G024082F01AtanUp - q11EdgeS000G024082F01AtanDown)) = q11EdgeS000G024082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b88211b690bae8a : q11EdgeS000G024082F01AtanShifted.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af4e834a164c77d9 : q11EdgeS000G024082F01AtanShifted.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanShifted_exact : atanS q11EdgeS000G024082F01AtanReduced = q11EdgeS000G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G024082F01AtanReduced q11EdgeS000G024082F01AtanRatio q11EdgeS000G024082F01AtanIndex q11EdgeS000G024082F01AtanSeries q11EdgeS000G024082F01AtanShifted
    q11EdgeS000G024082F01AtanIndex_exact q11EdgeS000G024082F01AtanRatio_exact q11EdgeS000G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01AtanSeries.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32bf9e6828b27416
  have hBridge5 : q11EdgeS000G024082F01AtanSeries.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62191aaf8e98cabb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G024082F01AtanSeries.lo) = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G024082F01AtanSeries.hi) = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G024082F01AtanShifted.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b88211b690bae8a
  have hBridge17 : q11EdgeS000G024082F01AtanShifted.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af4e834a164c77d9
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G024082F01AtanSeries.lo) = q11EdgeS000G024082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G024082F01AtanSeries.hi) = q11EdgeS000G024082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G024082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c36bb21c1e607996 : q11EdgeS000G024082F01AtanPositive.lo = N3.frac (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49f00774cf32f9cf : q11EdgeS000G024082F01AtanPositive.hi = N3.frac (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G024082F01AtanPositive_exact : atanP q11EdgeS000G024082F01AtanMagnitude = q11EdgeS000G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G024082F01AtanMagnitude q11EdgeS000G024082F01AtanReduced q11EdgeS000G024082F01AtanShifted q11EdgeS000G024082F01AtanPositive
    q11EdgeS000G024082F01AtanReduced_exact q11EdgeS000G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01AtanMagnitude = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (1 : Int) * 215185311650000000000 < (19534383711555031571221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19319198399905031571220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G024082F01AtanShifted.lo = N3.frac (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b88211b690bae8a
  have hBridge24 : q11EdgeS000G024082F01AtanShifted.hi = N3.frac (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af4e834a164c77d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3097917508224334899022844015205351922290635253153607065885167020547961535238143392117526940223544033756529562827857485138540422606551069659619863749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F01AtanShifted.hi) = N3.frac (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (3097917507968550130773658021749399745969330365670864911800860015903284872921158709819905530821381167721284607707444187933029535430059876389759537979 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F01AtanShifted.lo) = N3.frac (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G024082F01AtanPositive.lo = N3.frac (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c36bb21c1e607996
  have hBridge46 : q11EdgeS000G024082F01AtanPositive.hi = N3.frac (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_49f00774cf32f9cf
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G024082F01AtanShifted.hi) = q11EdgeS000G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G024082F01AtanShifted.lo) = q11EdgeS000G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G024082F01AtanValue_exact : atanI q11EdgeS000G024082F01AtanArgument = q11EdgeS000G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G024082F01AtanArgument q11EdgeS000G024082F01AtanMagnitude q11EdgeS000G024082F01AtanPositive q11EdgeS000G024082F01AtanValue
    q11EdgeS000G024082F01AtanMagnitude_exact q11EdgeS000G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01AtanArgument = N3.frac (19534383711555031571221) (215185311650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (215185311650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215185311649999999999 rfl
  have hInt7 : (0 : Int) * 215185311650000000000 ≤ (19534383711555031571221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534383711555031571221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G024082F01AtanPositive.lo = N3.frac (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c36bb21c1e607996
  have hBridge10 : q11EdgeS000G024082F01AtanPositive.hi = N3.frac (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_49f00774cf32f9cf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714997403245 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1473653072793312140763231074385820012672653324774224591384370807591202891421825603347711223462322546882116841975721703526884425836340052769733177393967892858404864 rfl
  have hInt13 : (8366970316639819400886728451427552536939780677629237006386357127479900441702196287344833599947849581821960778635644208368247821399919394274960175267948715534106639 : Int) * 1099511627776 < ((1714997403245 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3890542310239824992361465550981656498040756226325309462053843503868333469324037065960729496618815905300439467242256252418147848961997533122823622606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G024082F01AtanPositive.lo) = N3.frac (1714997403245) 1099511627776 := root129_rdn_cert (1714997403245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714997403247 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1473653102283320039656246740732941354621161275216544764794056701900529070352245645554630156640024637670480955141397565526569420242781950191128283411404597911093247 rfl
  have hInt17 : (8366970316644698108193692898982060572159872408884636212862735817017103523161651623624910010416018341923630792811924482866509367120975928213427484579142857076850673 : Int) * 1099511627776 ≤ (1714997403247 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3890542280749817093468449884634535156092248275882989288644157609559007290393617023753810563441113814512075354076580390418462854555555635701428516588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G024082F01AtanPositive.hi) = N3.frac (1714997403247) 1099511627776 := root129_rup_cert (1714997403247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G024082F01AtanValue.lo = N3.frac (1714997403245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G024082F01AtanValue.hi = N3.frac (1714997403247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714997403245 : Int) * 1099511627776 = (1714997403245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G024082F01AtanPositive.lo) = q11EdgeS000G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714997403247 : Int) * 1099511627776 = (1714997403247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G024082F01AtanPositive.hi) = q11EdgeS000G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G024082F01 : EV := ⟨⟨((1630175323307 : Rat) / 1099511627776), ((101885957707 : Rat) / 68719476736)⟩, ⟨((2996050008773 : Rat) / 2199023255552), ((2996050008775 : Rat) / 2199023255552)⟩, ⟨((1714997403245 : Rat) / 1099511627776), ((1714997403247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G024082F01AtU_exact : edge q11EdgeS000G024082F01U q11EdgeS000G024082Y = q11EdgeS000G024082F01 := by
  refine q11Edge082_exact q11EdgeS000G024082F01U q11EdgeS000G024082Y q11EdgeS000G024082F01LogArgument q11EdgeS000G024082F01AtanArgument q11EdgeS000G024082F01LogValue q11EdgeS000G024082F01AtanValue q11EdgeS000G024082F01
    q11EdgeS000G024082F01LogArgument_exact q11EdgeS000G024082F01AtanArgument_exact q11EdgeS000G024082F01LogValue_exact q11EdgeS000G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G024082F01U = N3.frac (19534383711555031571221) (5001765973888747645000) := rfl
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
  have hInt18 : (0 : Int) * 5001765973888747645000 ≤ (19534383711555031571221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534383711555031571221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000353194777749529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000353194777749528 rfl
  have hInt22 : (0 : Int) * 1000353194777749529 ≤ (43037062330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43037062330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G024082F01LogValue.lo = N3.frac (2996050008773) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G024082F01LogValue.hi = N3.frac (2996050008775) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996050008773 : Int) * (2199023255552 : Int) = (2996050008773 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) = N3.frac (2996050008773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996050008775 : Int) * (2199023255552 : Int) = (2996050008775 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) = N3.frac (2996050008775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G024082F01AtanValue.lo = N3.frac (1714997403245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G024082F01AtanValue.hi = N3.frac (1714997403247) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996050008773 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797026753221 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (797026753221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19534383711555031571221 : Int) * (797026753221 : Int) * (10998999695410053671768073175040000 : Int) = (15569426425793894194276423852652841 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (15569426425793894194276423852652841) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43037062330000000 : Int) * (1714997403245 : Int) * (8592968512039104431068807168 : Int) = (576628516712837572350390625 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.lo) = N3.frac (576628516712837572350390625) (8592968512039104431068807168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592968512039104431068807168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15569426425793894194276423852652841 : Int) * 8592968512039104431068807168 + (576628516712837572350390625 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (16307510927186326286884923852652841 : Int) * 10998999695410053671768073175040000 * 8592968512039104431068807168 := rfl
  have hBridge57 : ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.lo)) = N3.frac (16307510927186326286884923852652841) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996050008775 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797026753223 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (797026753223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001765973888747645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19534383711555031571221 : Int) * (797026753223 : Int) * (10998999695410053671768073175040000 : Int) = (15569426425832962961699533915795283 : Int) * 5001765973888747645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (15569426425832962961699533915795283) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000353194777749529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43037062330000000 : Int) * (1714997403247 : Int) * (505468736002300260651106304 : Int) = (33919324512559413320546875 : Int) * 1000353194777749529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.hi) = N3.frac (33919324512559413320546875) (505468736002300260651106304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (505468736002300260651106304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998999695410053671768073175040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15569426425832962961699533915795283 : Int) * 505468736002300260651106304 + (33919324512559413320546875 : Int) * 10998999695410053671768073175040000) * (10998999695410053671768073175040000 : Int) = (16307510927226255795554633915795283 : Int) * 10998999695410053671768073175040000 * 505468736002300260651106304 := rfl
  have hBridge77 : ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.hi)) = N3.frac (16307510927226255795554633915795283) (10998999695410053671768073175040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1630175323307 : Int) * 10998999695410053671768073175040000 ≤ (16307510927186326286884923852652841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6865859029559439182868381083631616 rfl
  have hInt80 : (16307510927186326286884923852652841 : Int) * 1099511627776 < ((1630175323307 : Int)+1) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4133140665850614488899692091408383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.lo))) = N3.frac (1630175323307) 1099511627776 := root129_rdn_cert (1630175323307 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998999695410053671768073175040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1630175323312 : Int)-1) * 10998999695410053671768073175040000 < (16307510927226255795554633915795283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6772819321648040367510233555140607 rfl
  have hInt84 : (16307510927226255795554633915795283 : Int) * 1099511627776 ≤ (1630175323312 : Int) * 10998999695410053671768073175040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4226180373762013304257839619899392 rfl
  have hBridge85 : (rup ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.hi))) = N3.frac (1630175323312) 1099511627776 := root129_rup_cert (1630175323312 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G024082F01.g.lo = N3.frac (1630175323307) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1630175323307 : Int) * 1099511627776 = (1630175323307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.lo))) = q11EdgeS000G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G024082F01.g.hi = N3.frac (101885957707) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1630175323312 : Int) * 68719476736 = (101885957707 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G024082Y * q11EdgeS000G024082F01AtanValue.hi))) = q11EdgeS000G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G024082F01.l.lo = N3.frac (2996050008773) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996050008773 : Int) * 2199023255552 = (2996050008773 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.lo) = q11EdgeS000G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G024082F01.l.hi = N3.frac (2996050008775) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996050008775 : Int) * 2199023255552 = (2996050008775 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G024082F01LogValue.hi) = q11EdgeS000G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G024082F01.a.lo = N3.frac (1714997403245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714997403245 : Int) * 1099511627776 = (1714997403245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G024082F01AtanValue.lo = q11EdgeS000G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G024082F01.a.hi = N3.frac (1714997403247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714997403247 : Int) * 1099511627776 = (1714997403247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G024082F01AtanValue.hi = q11EdgeS000G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G024082F01_exact : edge (q11EdgeS000G024082X + frequencyEdge 1) q11EdgeS000G024082Y = q11EdgeS000G024082F01 := by
  rw [q11EdgeS000G024082F01U_exact]
  exact q11EdgeS000G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
